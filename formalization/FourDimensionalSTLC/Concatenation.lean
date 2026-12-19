import FourDimensionalSTLC.NegativeBounds
import FourDimensionalSTLC.Steering

namespace FourDimensionalSTLC
open MeasureTheory Set Filter
noncomputable section

lemma steerX_lipschitzOnWith {Δ : ℝ} (hΔ : 0 < Δ) (ξ : State) :
    ∃ K : NNReal, LipschitzOnWith K (steerX Δ ξ) (Icc 0 Δ) := by
  let K : NNReal := ⟨|steerU Δ ξ|, abs_nonneg _⟩
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 Δ)
  · intro t ht
    exact (steerX_deriv hΔ.ne' ξ t).differentiableAt
  · intro t ht
    rw [(steerX_deriv hΔ.ne' ξ t).deriv]
    change |steerU Δ ξ| ≤ |steerU Δ ξ|
    rfl
  · exact convex_Icc 0 Δ

lemma steerY_lipschitzOnWith {Δ : ℝ} (hΔ : 0 < Δ) (ξ : State) :
    ∃ K : NNReal, LipschitzOnWith K (steerY Δ ξ) (Icc 0 Δ) := by
  have hc : ContinuousOn (steerH Δ ξ) (Icc 0 Δ) := by
    unfold steerH
    fun_prop
  rcases isCompact_Icc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 Δ)
  · intro t ht
    exact (steerY_deriv hΔ.ne' ξ t).differentiableAt
  · intro t ht
    rw [(steerY_deriv hΔ.ne' ξ t).deriv]
    change ‖steerH Δ ξ t‖ ≤ max C 0
    exact le_trans (hC t ht) (le_max_left _ _)
  · exact convex_Icc 0 Δ

lemma steerH_lipschitzOnWith {Δ : ℝ} (hΔ : 0 < Δ) (ξ : State)
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1) :
    LipschitzOnWith (1 : NNReal) (steerH Δ ξ) (Icc 0 Δ) := by
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 Δ)
  · intro t ht
    exact (steerH_deriv hΔ.ne' ξ t).differentiableAt
  · intro t ht
    rw [(steerH_deriv hΔ.ne' ξ t).deriv]
    change |steerV Δ ξ t| ≤ 1
    exact hV t ht
  · exact convex_Icc 0 Δ

lemma steerZ_lipschitzOnWith {Δ : ℝ} (hΔ : 0 < Δ) (ξ : State) :
    ∃ K : NNReal, LipschitzOnWith K (steerZ Δ ξ) (Icc 0 Δ) := by
  exact intervalPrimitive_lipschitzOnWith
    (steerIntegrand_continuous hΔ.ne' ξ) hΔ.le

def steeringAppendPath {τ Δ : ℝ} (γ : Trajectory 0 τ) (ζ : ℝ) (ξ : State) (t : ℝ) : State :=
  if t ≤ τ then γ.path t else
    ![steerX Δ ξ (t-τ), steerY Δ ξ (t-τ), steerH Δ ξ (t-τ),
      ζ + steerZ Δ ξ (t-τ)]

def steeringAppendU {τ Δ : ℝ} (γ : Trajectory 0 τ) (ξ : State) (t : ℝ) : ℝ :=
  if t ≤ τ then γ.controlU t else steerU Δ ξ

def steeringAppendV {τ Δ : ℝ} (γ : Trajectory 0 τ) (ξ : State) (t : ℝ) : ℝ :=
  if t ≤ τ then γ.controlV t else steerV Δ ξ (t-τ)

lemma steeringAppendPath_ac {τ Δ : ℝ} (hτ : 0 ≤ τ) (hΔ : 0 < Δ)
    (γ : Trajectory 0 τ) (ζ : ℝ) (ξ : State)
    (hγ : γ.endpoint = ![0, 0, 0, ζ])
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1)
    (hLip : ∀ i : Fin 4, ∃ K : NNReal,
      LipschitzOnWith K (fun t => γ.path t i) (Icc 0 τ)) :
    ∀ i : Fin 4, AbsolutelyContinuousOnInterval
      (fun t => steeringAppendPath (Δ := Δ) γ ζ ξ t i) 0 (τ + Δ) := by
  have htotal : τ ≤ τ + Δ := by linarith
  intro i
  rcases hLip i with ⟨Kγ, hγlip⟩
  have hshiftX := shift_lipschitzOnWith (c := τ) (d := Δ)
    (steerX_lipschitzOnWith hΔ ξ).choose_spec
  have hshiftY := shift_lipschitzOnWith (c := τ) (d := Δ)
    (steerY_lipschitzOnWith hΔ ξ).choose_spec
  have hshiftH := shift_lipschitzOnWith (c := τ) (d := Δ)
    (steerH_lipschitzOnWith hΔ ξ hV)
  have hshiftZ := shift_add_lipschitzOnWith (c := τ) (d := Δ) (z₀ := ζ)
    (steerZ_lipschitzOnWith hΔ ξ).choose_spec
  have hsecond : ∃ K : NNReal, LipschitzOnWith K
      (fun t => (![steerX Δ ξ (t-τ), steerY Δ ξ (t-τ), steerH Δ ξ (t-τ),
        ζ + steerZ Δ ξ (t-τ)] : State) i) (Icc τ (τ+Δ)) := by
    fin_cases i
    · exact ⟨(steerX_lipschitzOnWith hΔ ξ).choose, hshiftX⟩
    · exact ⟨(steerY_lipschitzOnWith hΔ ξ).choose, hshiftY⟩
    · exact ⟨1, hshiftH⟩
    · exact ⟨(steerZ_lipschitzOnWith hΔ ξ).choose, hshiftZ⟩
  rcases hsecond with ⟨K₂, h₂⟩
  let K : NNReal := max Kγ K₂
  have h₁ : LipschitzOnWith K (fun t => γ.path t i) (Icc 0 τ) :=
    lipschitzOnWith_mono_coeff (le_max_left _ _) hγlip
  have h₂' : LipschitzOnWith K
      (fun t => (![steerX Δ ξ (t-τ), steerY Δ ξ (t-τ), steerH Δ ξ (t-τ),
        ζ + steerZ Δ ξ (t-τ)] : State) i) (Icc τ (τ+Δ)) :=
    lipschitzOnWith_mono_coeff (le_max_right _ _) h₂
  have hmatch : γ.path τ i =
      (![steerX Δ ξ (τ-τ), steerY Δ ξ (τ-τ), steerH Δ ξ (τ-τ),
        ζ + steerZ Δ ξ (τ-τ)] : State) i := by
    calc
      γ.path τ i = γ.endpoint i := rfl
      _ = (![0, 0, 0, ζ] : State) i := congrFun hγ i
      _ = (![steerX Δ ξ (τ-τ), steerY Δ ξ (τ-τ), steerH Δ ξ (τ-τ),
        ζ + steerZ Δ ξ (τ-τ)] : State) i := by
          fin_cases i <;> simp [steerX, steerY, steerH, steerZ]
  have hpiece := piecewise_absolutelyContinuousOnInterval hτ htotal h₁ h₂' hmatch
  have hfun : (fun t => steeringAppendPath (Δ := Δ) γ ζ ξ t i) =
      (fun x => if x ≤ τ then γ.path x i else
        (![steerX Δ ξ (x-τ), steerY Δ ξ (x-τ), steerH Δ ξ (x-τ),
          ζ + steerZ Δ ξ (x-τ)] : State) i) := by
    funext t
    by_cases ht : t ≤ τ <;> simp [steeringAppendPath, ht]
  rw [hfun]
  exact hpiece

lemma three_piece_lipschitzOnWith {a c d b : ℝ} (h0c : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) {f g h : ℝ → ℝ} {Kf Kg Kh : NNReal}
    (hf : LipschitzOnWith Kf f (Icc a c))
    (hg : LipschitzOnWith Kg g (Icc c d))
    (hh : LipschitzOnWith Kh h (Icc d b))
    (hmatch₁ : f c = g c) (hmatch₂ : g d = h d) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun t => if t ≤ d then if t ≤ c then f t else g t else h t) (Icc a b) := by
  let K : NNReal := max (max Kf Kg) Kh
  have hf' : LipschitzOnWith K f (Icc a c) :=
    lipschitzOnWith_mono_coeff (by exact le_trans (le_max_left _ _) (le_max_left _ _)) hf
  have hg' : LipschitzOnWith K g (Icc c d) :=
    lipschitzOnWith_mono_coeff (by exact le_trans (le_max_right _ _) (le_max_left _ _)) hg
  have hh' : LipschitzOnWith K h (Icc d b) :=
    lipschitzOnWith_mono_coeff (le_max_right _ _) hh
  have hfg := piecewise_lipschitzOnWith h0c hcd hf' hg' hmatch₁
  have hfg' : LipschitzOnWith K (fun t => if t ≤ c then f t else g t) (Icc a d) := hfg
  have hmatch₂' : (if d ≤ c then f d else g d) = h d := by
    by_cases hdc : d ≤ c
    · have hEq : d = c := le_antisymm hdc hcd
      subst d
      simpa [hmatch₁] using hmatch₂
    · simpa [hdc] using hmatch₂
  have hall := piecewise_lipschitzOnWith (le_trans h0c hcd) hdb hfg' hh' hmatch₂'
  exact ⟨K, hall⟩

lemma negativeLoopPath_lipschitzOnWith {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a)
    (hβ : 0 < β) (hlog : Real.log (a / b) = L) :
    ∀ i : Fin 4, ∃ K : NNReal, LipschitzOnWith K
      (fun t => negativeLoopPath β b L a t i) (Icc 0 (negativeLoopDuration β a)) := by
  have ha0 : 0 < a := lt_of_lt_of_le hb ha
  have hd : 0 < turnDuration β a := turnDuration_pos hβ ha0
  have h0a : 0 ≤ a := ha0.le
  have hsecond : a ≤ a + turnDuration β a := le_add_of_nonneg_right hd.le
  have htotal : a + turnDuration β a ≤ negativeLoopDuration β a := by
    simp [negativeLoopDuration]
    linarith
  intro i
  fin_cases i
  · have hf : LipschitzOnWith (1 : NNReal)
        (fun t : ℝ => negativeOuterPath β b L t 0) (Icc 0 a) := by
      simpa [negativeOuterPath] using (id_lipschitzOnWith (a := 0) (b := a))
    have hg : LipschitzOnWith (0 : NNReal)
        (fun t : ℝ => turnShiftPath β a (negativeOuterZ β b L a) (t-a) 0)
        (Icc a (a + turnDuration β a)) := by
      simpa [turnShiftPath] using
        (constant_lipschitzOnWith (c := a) (a := a) (b := a + turnDuration β a))
    have hh0 := shift_lipschitzOnWith (c := a + turnDuration β a) (d := a)
      (returnX_lipschitzOnWith (a := a))
    have hh : LipschitzOnWith (1 : NNReal)
        (fun t : ℝ => returnShiftPath β a
          (negativeOuterZ β b L a + turnZ β a (turnDuration β a))
          (t-(a + turnDuration β a)) 0)
        (Icc (a + turnDuration β a) (negativeLoopDuration β a)) := by
      convert hh0 using 1 <;>
        simp [returnShiftPath, negativeLoopDuration, sub_eq_add_neg,
          add_assoc, add_left_comm, add_comm] <;> ring
    have hm1 : (fun t : ℝ => negativeOuterPath β b L t 0) a =
        (fun t : ℝ => turnShiftPath β a (negativeOuterZ β b L a) (t-a) 0) a := by
      simp [negativeOuterPath, turnShiftPath]
    have hm2 : (fun t : ℝ => turnShiftPath β a (negativeOuterZ β b L a) (t-a) 0)
        (a + turnDuration β a) =
        (fun t : ℝ => returnShiftPath β a
          (negativeOuterZ β b L a + turnZ β a (turnDuration β a))
          (t-(a + turnDuration β a)) 0) (a + turnDuration β a) := by
      simp [turnShiftPath, returnShiftPath, returnX]
    rcases three_piece_lipschitzOnWith (a := 0) (c := a)
      (d := a + turnDuration β a) (b := negativeLoopDuration β a)
      (by exact h0a) hsecond htotal hf hg hh hm1 hm2 with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    change LipschitzOnWith K (fun t => negativeLoopPath β b L a t 0)
      (Icc 0 (negativeLoopDuration β a))
    have hfun : (fun t => negativeLoopPath β b L a t 0) =
        (fun t => if t ≤ a + turnDuration β a then
          if t ≤ a then negativeOuterPath β b L t 0
          else turnShiftPath β a (negativeOuterZ β b L a) (t-a) 0
        else returnShiftPath β a
          (negativeOuterZ β b L a + turnZ β a (turnDuration β a))
          (t-(a + turnDuration β a)) 0) := by
      funext t
      by_cases h₁ : t ≤ a
      · have h₂ : t ≤ a + turnDuration β a := by linarith
        simp [negativeLoopPath, h₁, h₂]
      · by_cases h₂ : t ≤ a + turnDuration β a <;> simp [negativeLoopPath, h₁, h₂]
    rw [hfun]
    exact hK
  · rcases cutoffY_lipschitzOnWith (β := β) hb hL ha with ⟨Ko, ho⟩
    rcases turnY_lipschitzOnWith (β := β) hβ ha0 with ⟨Kt, ht0⟩
    rcases returnY_lipschitzOnWith (β := β) ha0 with ⟨Kr, hr0⟩
    have ht := shift_lipschitzOnWith (c := a) (d := turnDuration β a) ht0
    have hr := shift_lipschitzOnWith (c := a + turnDuration β a) (d := a) hr0
    have ht' : LipschitzOnWith Kt (fun t => turnY β a (t-a))
        (Icc a (a + turnDuration β a)) := ht
    have hr' : LipschitzOnWith Kr (fun t => returnY β a (t-(a + turnDuration β a)))
        (Icc (a + turnDuration β a) (negativeLoopDuration β a)) := by
      have hdur : negativeLoopDuration β a = a + turnDuration β a + a := by
        simp [negativeLoopDuration]
        ring
      simpa [hdur] using hr
    have hm1 : cutoffY β b L a = turnY β a 0 := by
      rw [cutoffY_outer_value hb ha hL hlog]
      exact (turnY_endpoint_values hβ ha0).1.symm
    have hm2 : turnY β a (a + turnDuration β a - a) =
        returnY β a (a + turnDuration β a - (a + turnDuration β a)) := by
      simp only [sub_self, sub_add_cancel]
      rw [(return_endpoint_values (β := β) (a := a) ha0).2.1]
      simpa using (turnY_endpoint_values hβ ha0).2
    rcases three_piece_lipschitzOnWith (a := 0) (c := a)
      (d := a + turnDuration β a) (b := negativeLoopDuration β a)
      (by exact h0a) hsecond htotal (by simpa [negativeOuterPath] using ho)
      (by simpa [turnShiftPath] using ht') (by simpa [returnShiftPath] using hr')
      (by simpa using hm1) (by simpa using hm2)
      with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    change LipschitzOnWith K (fun t => negativeLoopPath β b L a t 1)
      (Icc 0 (negativeLoopDuration β a))
    have hfun : (fun t => negativeLoopPath β b L a t 1) =
        (fun t => if t ≤ a + turnDuration β a then
          if t ≤ a then cutoffY β b L t else turnY β a (t-a)
        else returnY β a (t-(a + turnDuration β a))) := by
      funext t
      by_cases h₁ : t ≤ a
      · have h₂ : t ≤ a + turnDuration β a := by linarith
        simp [negativeLoopPath, negativeOuterPath, negativeOuterY, turnShiftPath,
          returnShiftPath, h₁, h₂]
      · by_cases h₂ : t ≤ a + turnDuration β a <;>
          simp [negativeLoopPath, negativeOuterPath, negativeOuterY, turnShiftPath,
            returnShiftPath, h₁, h₂]
    rw [hfun]
    exact hK
  · rcases cutoffH_lipschitzOnWith (β := β) hb hL ha with ⟨Ko, ho⟩
    rcases turnH_lipschitzOnWith (β := β) hβ ha0 with ⟨Kt, ht0⟩
    rcases returnH_lipschitzOnWith (β := β) ha0 with ⟨Kr, hr0⟩
    have ht := shift_lipschitzOnWith (c := a) (d := turnDuration β a) ht0
    have hr := shift_lipschitzOnWith (c := a + turnDuration β a) (d := a) hr0
    have ht' : LipschitzOnWith Kt (fun t => turnH β a (t-a))
        (Icc a (a + turnDuration β a)) := ht
    have hr' : LipschitzOnWith Kr (fun t => returnH β a (t-(a + turnDuration β a)))
        (Icc (a + turnDuration β a) (negativeLoopDuration β a)) := by
      have hdur : negativeLoopDuration β a = a + turnDuration β a + a := by
        simp [negativeLoopDuration]
        ring
      simpa [hdur] using hr
    have hm1 : cutoffH β b L a = turnH β a 0 := by
      rw [cutoffH_outer_value (β := β) (b := b) (L := L) (a := a)
        hb ha hL hlog]
      have hh := (turnH_endpoint_values hβ ha0).1
      convert hh.symm using 1 <;> ring
    have hm2 : turnH β a (a + turnDuration β a - a) =
        returnH β a (a + turnDuration β a - (a + turnDuration β a)) := by
      simp only [sub_self, sub_add_cancel]
      rw [(return_endpoint_values (β := β) (a := a) ha0).2.2.1]
      have hh := (turnH_endpoint_values hβ ha0).2
      convert hh using 1 <;> ring
    rcases three_piece_lipschitzOnWith (a := 0) (c := a)
      (d := a + turnDuration β a) (b := negativeLoopDuration β a)
      (by exact h0a) hsecond htotal (by simpa [negativeOuterPath] using ho)
      (by simpa [turnShiftPath] using ht') (by simpa [returnShiftPath] using hr')
      (by simpa using hm1) (by simpa using hm2)
      with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    change LipschitzOnWith K (fun t => negativeLoopPath β b L a t 2)
      (Icc 0 (negativeLoopDuration β a))
    have hfun : (fun t => negativeLoopPath β b L a t 2) =
        (fun t => if t ≤ a + turnDuration β a then
          if t ≤ a then cutoffH β b L t else turnH β a (t-a)
        else returnH β a (t-(a + turnDuration β a))) := by
      funext t
      by_cases h₁ : t ≤ a
      · have h₂ : t ≤ a + turnDuration β a := by linarith
        simp [negativeLoopPath, negativeOuterPath, negativeOuterH, turnShiftPath,
          returnShiftPath, h₁, h₂]
      · by_cases h₂ : t ≤ a + turnDuration β a <;>
          simp [negativeLoopPath, negativeOuterPath, negativeOuterH, turnShiftPath,
            returnShiftPath, h₁, h₂]
    rw [hfun]
    exact hK
  · rcases negativeOuterZ_lipschitzOnWith (β := β) hb hL ha with ⟨Ko, ho⟩
    rcases turnZ_lipschitzOnWith (β := β) hβ ha0 with ⟨Kt, ht0⟩
    rcases returnZ_lipschitzOnWith (β := β) ha0.le with ⟨Kr, hr0⟩
    have ht := shift_add_lipschitzOnWith (c := a) (d := turnDuration β a)
      (z₀ := negativeOuterZ β b L a) ht0
    have hr := shift_add_lipschitzOnWith (c := a + turnDuration β a) (d := a)
      (z₀ := negativeOuterZ β b L a + turnZ β a (turnDuration β a)) hr0
    have hr' : LipschitzOnWith Kr
        (fun t => negativeOuterZ β b L a + turnZ β a (turnDuration β a) +
          returnZ β a (t-(a + turnDuration β a)))
        (Icc (a + turnDuration β a) (negativeLoopDuration β a)) := by
      have hdur : negativeLoopDuration β a = a + turnDuration β a + a := by
        simp [negativeLoopDuration]
        ring
      simpa [hdur] using hr
    have hm1 : negativeOuterZ β b L a =
        negativeOuterZ β b L a + turnZ β a (0) := by simp [turnZ]
    have hm2 : negativeOuterZ β b L a + turnZ β a (a + turnDuration β a - a) =
        negativeOuterZ β b L a + turnZ β a (turnDuration β a) +
          returnZ β a (a + turnDuration β a - (a + turnDuration β a)) := by
      simp [returnZ]
    rcases three_piece_lipschitzOnWith (a := 0) (c := a)
      (d := a + turnDuration β a) (b := negativeLoopDuration β a)
      (by exact h0a) hsecond htotal (by simpa [negativeOuterPath] using ho)
      (by simpa [turnShiftPath] using ht) (by simpa [returnShiftPath] using hr')
      (by simpa using hm1) (by simpa using hm2)
      with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    change LipschitzOnWith K (fun t => negativeLoopPath β b L a t 3)
      (Icc 0 (negativeLoopDuration β a))
    have hfun : (fun t => negativeLoopPath β b L a t 3) =
        (fun t => if t ≤ a + turnDuration β a then
          if t ≤ a then negativeOuterZ β b L t
          else negativeOuterZ β b L a + turnZ β a (t-a)
        else negativeOuterZ β b L a + turnZ β a (turnDuration β a) +
          returnZ β a (t-(a + turnDuration β a))) := by
      funext t
      by_cases h₁ : t ≤ a
      · have h₂ : t ≤ a + turnDuration β a := by linarith
        simp [negativeLoopPath, negativeOuterPath, negativeOuterZ, turnShiftPath,
          returnShiftPath, h₁, h₂]
      · by_cases h₂ : t ≤ a + turnDuration β a <;>
          simp [negativeLoopPath, negativeOuterPath, negativeOuterZ, turnShiftPath,
            returnShiftPath, h₁, h₂]
    rw [hfun]
    exact hK

def steeringAppendTrajectory {τ Δ : ℝ} (hτ : 0 ≤ τ) (hΔ : 0 < Δ)
    (γ : Trajectory 0 τ) (ζ : ℝ) (ξ : State)
    (hγ : γ.endpoint = ![0, 0, 0, ζ])
    (hU : |steerU Δ ξ| ≤ 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1)
    (hLip : ∀ i : Fin 4, ∃ K : NNReal,
      LipschitzOnWith K (fun t => γ.path t i) (Icc 0 τ)) :
    Trajectory 0 (τ + Δ) where
  path := steeringAppendPath (Δ := Δ) γ ζ ξ
  initial := by
    funext i
    simp [steeringAppendPath, hτ, γ.initial]
  ac := steeringAppendPath_ac hτ hΔ γ ζ ξ hγ hV hLip
  controlU := steeringAppendU (Δ := Δ) γ ξ
  controlV := steeringAppendV (Δ := Δ) γ ξ
  controls := by
    refine ⟨?_, ?_, ?_⟩
    · have h₁ := γ.controls.1.indicator (s := Iic τ) measurableSet_Iic
      have h₂ := (aestronglyMeasurable_const :
        AEStronglyMeasurable (fun _ : ℝ => steerU Δ ξ) volume).indicator
          (s := (Iic τ)ᶜ) measurableSet_Iic.compl
      have hsum := h₁.add h₂
      convert hsum using 1
      funext t
      by_cases ht : t ≤ τ <;> simp [steeringAppendU, ht, Set.indicator]
    · have hmV : Measurable (steerV Δ ξ) := by
        unfold steerV
        fun_prop
      have hmV' : Measurable (fun t : ℝ => steerV Δ ξ (t - τ)) := by
        fun_prop
      have h₂ : AEStronglyMeasurable (fun t : ℝ => steerV Δ ξ (t - τ)) volume :=
        hmV'.aestronglyMeasurable
      have h₂' := h₂.indicator (s := (Iic τ)ᶜ) measurableSet_Iic.compl
      have h₁ := γ.controls.2.1.indicator (s := Iic τ) measurableSet_Iic
      have hsum := h₁.add h₂'
      convert hsum using 1
      funext t
      by_cases ht : t ≤ τ <;> simp [steeringAppendV, ht, Set.indicator]
    · filter_upwards [γ.controls.2.2] with t hγctl
      intro ht
      by_cases hfirst : t ≤ τ
      · simpa [steeringAppendU, steeringAppendV, hfirst] using
          (hγctl ⟨ht.1, hfirst⟩)
      · have hτlt : τ < t := lt_of_not_ge hfirst
        have hs : t - τ ∈ Icc (0 : ℝ) Δ := by
          constructor
          · linarith
          · linarith [ht.2]
        simpa [steeringAppendU, steeringAppendV, hfirst] using
          (show |steerU Δ ξ| ≤ 1 ∧ |steerV Δ ξ (t-τ)| ≤ 1 from
            ⟨hU, hV (t - τ) hs⟩)
  equation := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ τ := by
      simp [ae_iff, measure_singleton]
    filter_upwards [γ.equation, hne] with t ht hτne htI i
    by_cases hfirst : t < τ
    · have hbase := ht ⟨htI.1, hfirst.le⟩ i
      have hev : (fun s => steeringAppendPath (Δ := Δ) γ ζ ξ s i) =ᶠ[nhds t]
          (fun s => γ.path s i) := by
        filter_upwards [eventually_lt_nhds hfirst] with s hs
        simp [steeringAppendPath, hs.le]
      have hstate : rhs 0 (steeringAppendPath (Δ := Δ) γ ζ ξ t)
          (steeringAppendU (Δ := Δ) γ ξ t) (steeringAppendV (Δ := Δ) γ ξ t) i =
          rhs 0 (γ.path t) (γ.controlU t) (γ.controlV t) i := by
        simp [steeringAppendPath, steeringAppendU, steeringAppendV, hfirst.le]
      rw [hstate]
      exact hbase.congr_of_eventuallyEq hev
    · have hτlt : τ < t := lt_of_le_of_ne (le_of_not_gt hfirst) (Ne.symm hτne)
      have hshift : HasDerivAt
          (fun s => (![steerX Δ ξ (s-τ), steerY Δ ξ (s-τ), steerH Δ ξ (s-τ),
            ζ + steerZ Δ ξ (s-τ)] : State) i)
          (rhs 0 (steerPath Δ ξ (t-τ)) (steerU Δ ξ) (steerV Δ ξ (t-τ)) i) t := by
        fin_cases i
        · simpa [steerPath, Function.comp_def] using
            (hasDerivAt_shift_sub_const (steerPath_equation hΔ.ne' ξ (t-τ) 0))
        · simpa [steerPath, Function.comp_def] using
            (hasDerivAt_shift_sub_const (steerPath_equation hΔ.ne' ξ (t-τ) 1))
        · simpa [steerPath, Function.comp_def] using
            (hasDerivAt_shift_sub_const (steerPath_equation hΔ.ne' ξ (t-τ) 2))
        · simpa [steerPath, Function.comp_def] using
            (hasDerivAt_shift_add_sub_const (z₀ := ζ)
              (steerPath_equation hΔ.ne' ξ (t-τ) 3))
      have hev : (fun s => steeringAppendPath (Δ := Δ) γ ζ ξ s i) =ᶠ[nhds t]
          (fun s => (![steerX Δ ξ (s-τ), steerY Δ ξ (s-τ), steerH Δ ξ (s-τ),
            ζ + steerZ Δ ξ (s-τ)] : State) i) := by
        filter_upwards [eventually_gt_nhds hτlt] with s hs
        simp [steeringAppendPath, not_le.mpr hs]
      have hder := hshift.congr_of_eventuallyEq hev
      have hnot : ¬ t ≤ τ := not_le.mpr hτlt
      have hstate : rhs 0 (steeringAppendPath (Δ := Δ) γ ζ ξ t)
          (steeringAppendU (Δ := Δ) γ ξ t) (steeringAppendV (Δ := Δ) γ ξ t) i =
          rhs 0 (steerPath Δ ξ (t-τ)) (steerU Δ ξ) (steerV Δ ξ (t-τ)) i := by
        fin_cases i
        · simp [rhs_x, steeringAppendU, steeringAppendV, hnot]
        · simp [rhs_y, steeringAppendPath, steeringAppendU, steeringAppendV,
            steerPath, hnot]
        · simp [rhs_h, steeringAppendU, steeringAppendV, hnot]
        · simp [rhs_apply, steeringAppendPath, steeringAppendU, steeringAppendV,
            steerPath, steerState, squareCost, qPlus, qMinus, x, y, h, hnot]
      rw [hstate]
      exact hder

lemma steeringAppendTrajectory_endpoint {τ Δ : ℝ} (hτ : 0 ≤ τ) (hΔ : 0 < Δ)
    (γ : Trajectory 0 τ) (ζ : ℝ) (ξ : State)
    (hγ : γ.endpoint = ![0, 0, 0, ζ])
    (hU : |steerU Δ ξ| ≤ 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1)
    (hLip : ∀ i : Fin 4, ∃ K : NNReal,
      LipschitzOnWith K (fun t => γ.path t i) (Icc 0 τ)) :
    (steeringAppendTrajectory hτ hΔ γ ζ ξ hγ hU hV hLip).endpoint =
      ![x ξ, y ξ, h ξ, ζ + ∫ s in (0 : ℝ)..Δ, steerIntegrand Δ ξ s] := by
  funext i
  have hnot : ¬ (τ + Δ ≤ τ) := by linarith
  dsimp [Trajectory.endpoint, steeringAppendTrajectory]
  change steeringAppendPath (Δ := Δ) γ ζ ξ (τ + Δ) i =
    (![x ξ, y ξ, h ξ, ζ + ∫ s in (0 : ℝ)..Δ, steerIntegrand Δ ξ s] : State) i
  fin_cases i
  · simp [steeringAppendPath, hnot, steerX, hΔ.ne']
  · simp [steeringAppendPath, hnot, steerY, hΔ.ne']
    ring
  · simp [steeringAppendPath, hnot, steerH, hΔ.ne']
    ring
  · simp [steeringAppendPath, hnot, steerZ]

def negativeLoopSteeringTrajectory {β b L a Δ : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) (hβ : 0 < β)
    (hlog : Real.log (a / b) = L)
    (houter : ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1)
    (hreturn : 2 * β * a^((-5 : ℝ)/2) ≤ 1)
    (hΔ : 0 < Δ) (ξ : State)
    (hU : |steerU Δ ξ| ≤ 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1) :
    Trajectory 0 (negativeLoopDuration β a + Δ) := by
  let γ := negativeLoopTrajectory hb hL ha hβ hlog houter hreturn
  let ζ : ℝ := negativeOuterZ β b L a + turnZ β a (turnDuration β a) + returnZ β a a
  have hτ : 0 ≤ negativeLoopDuration β a := by
    have ha0 : 0 < a := lt_of_lt_of_le hb ha
    have hd : 0 < turnDuration β a := turnDuration_pos hβ ha0
    simp [negativeLoopDuration]
    linarith
  have hγ : γ.endpoint = ![0, 0, 0, ζ] := by
    dsimp [γ, ζ]
    exact negativeLoopTrajectory_endpoint hb hL ha hβ hlog houter hreturn
  exact steeringAppendTrajectory hτ hΔ γ ζ ξ hγ hU hV
    (negativeLoopPath_lipschitzOnWith hb hL ha hβ hlog)

lemma negativeLoopSteeringTrajectory_endpoint {β b L a Δ : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) (hβ : 0 < β)
    (hlog : Real.log (a / b) = L)
    (houter : ∀ t ∈ Icc (0 : ℝ) a, |negativeOuterV β b L t| ≤ 1)
    (hreturn : 2 * β * a^((-5 : ℝ)/2) ≤ 1)
    (hΔ : 0 < Δ) (ξ : State)
    (hU : |steerU Δ ξ| ≤ 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1) :
    (negativeLoopSteeringTrajectory hb hL ha hβ hlog houter hreturn hΔ ξ hU hV).endpoint =
      ![x ξ, y ξ, h ξ,
        negativeOuterZ β b L a + turnZ β a (turnDuration β a) + returnZ β a a +
          ∫ s in (0 : ℝ)..Δ, steerIntegrand Δ ξ s] := by
  let γ := negativeLoopTrajectory hb hL ha hβ hlog houter hreturn
  let ζ : ℝ := negativeOuterZ β b L a + turnZ β a (turnDuration β a) + returnZ β a a
  have hτ : 0 ≤ negativeLoopDuration β a := by
    have ha0 : 0 < a := lt_of_lt_of_le hb ha
    have hd : 0 < turnDuration β a := turnDuration_pos hβ ha0
    simp [negativeLoopDuration]
    linarith
  have hγ : γ.endpoint = ![0, 0, 0, ζ] := by
    dsimp [γ, ζ]
    exact negativeLoopTrajectory_endpoint hb hL ha hβ hlog houter hreturn
  have happend := steeringAppendTrajectory_endpoint hτ hΔ γ ζ ξ hγ hU hV
    (negativeLoopPath_lipschitzOnWith hb hL ha hβ hlog)
  simpa [negativeLoopSteeringTrajectory, γ, ζ] using happend

lemma positiveLoopPath_lipschitzOnWith {T : ℝ} (hT : 0 ≤ T) :
    ∀ i : Fin 4, ∃ K : NNReal, LipschitzOnWith K
      (fun t => positivePath T t i) (Icc 0 T) := by
  intro i
  fin_cases i
  · refine ⟨0, ?_⟩
    simpa [positivePath] using
      (constant_lipschitzOnWith (c := (0 : ℝ)) (a := 0) (b := T))
  · have hc : ContinuousOn (positiveH T) (Icc 0 T) := by
      unfold positiveH
      fun_prop
    rcases isCompact_Icc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
    let K : NNReal := ⟨max C 0, le_max_right _ _⟩
    refine ⟨K, ?_⟩
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 T)
    · intro t ht
      exact (positiveY_deriv T t).differentiableAt
    · intro t ht
      change ‖deriv (fun s => positiveY T s) t‖₊ ≤ K
      rw [(positiveY_deriv T t).deriv]
      change ‖positiveH T t‖ ≤ max C 0
      exact le_trans (hC t ht) (le_max_left _ _)
    · exact convex_Icc 0 T
  · have hc : ContinuousOn (positiveAccel T) (Icc 0 T) := by
      unfold positiveAccel
      fun_prop
    rcases isCompact_Icc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
    let K : NNReal := ⟨max C 0, le_max_right _ _⟩
    refine ⟨K, ?_⟩
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 T)
    · intro t ht
      exact (positiveH_deriv T t).differentiableAt
    · intro t ht
      change ‖deriv (fun s => positiveH T s) t‖₊ ≤ K
      rw [(positiveH_deriv T t).deriv]
      change ‖positiveAccel T t‖ ≤ max C 0
      exact le_trans (hC t ht) (le_max_left _ _)
    · exact convex_Icc 0 T
  · have hc : ContinuousOn (fun t : ℝ => (17/8 : ℝ) * t^4 * (T-t)^4)
        (Icc 0 T) := by fun_prop
    rcases isCompact_Icc.exists_bound_of_continuousOn hc with ⟨C, hC⟩
    let K : NNReal := ⟨max C 0, le_max_right _ _⟩
    refine ⟨K, ?_⟩
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc 0 T)
    · intro t ht
      exact (positiveZ_deriv T t).differentiableAt
    · intro t ht
      change ‖deriv (fun s => positiveZ T s) t‖₊ ≤ K
      rw [(positiveZ_deriv T t).deriv]
      change ‖(17/8 : ℝ) * t^4 * (T-t)^4‖ ≤ max C 0
      exact le_trans (hC t ht) (le_max_left _ _)
    · exact convex_Icc 0 T

def positiveLoopSteeringTrajectory {T Δ : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hΔ : 0 < Δ) (ξ : State)
    (hU : |steerU Δ ξ| ≤ 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1) :
    Trajectory 0 (T + Δ) := by
  let γ := positiveLoopTrajectory T hT.le hT1
  let ζ : ℝ := (17/8 : ℝ) * T^9 / 630
  have hγ : γ.endpoint = ![0, 0, 0, ζ] := by
    dsimp [γ, ζ]
    exact positiveLoop_endpoint T hT.le hT1
  exact steeringAppendTrajectory hT.le hΔ γ ζ ξ hγ hU hV
    (positiveLoopPath_lipschitzOnWith hT.le)

lemma positiveLoopSteeringTrajectory_endpoint {T Δ : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1) (hΔ : 0 < Δ) (ξ : State)
    (hU : |steerU Δ ξ| ≤ 1)
    (hV : ∀ t ∈ Icc (0 : ℝ) Δ, |steerV Δ ξ t| ≤ 1) :
    (positiveLoopSteeringTrajectory hT hT1 hΔ ξ hU hV).endpoint =
      ![x ξ, y ξ, h ξ, (17/8 : ℝ) * T^9 / 630 +
        ∫ s in (0 : ℝ)..Δ, steerIntegrand Δ ξ s] := by
  let γ := positiveLoopTrajectory T hT.le hT1
  let ζ : ℝ := (17/8 : ℝ) * T^9 / 630
  have hγ : γ.endpoint = ![0, 0, 0, ζ] := by
    dsimp [γ, ζ]
    exact positiveLoop_endpoint T hT.le hT1
  have h := steeringAppendTrajectory_endpoint hT.le hΔ γ ζ ξ hγ hU hV
    (positiveLoopPath_lipschitzOnWith hT.le)
  simpa [positiveLoopSteeringTrajectory, γ, ζ] using h

end
end FourDimensionalSTLC
