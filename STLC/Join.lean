module

public import STLC.Calculus

@[expose] public section

/-! Joining Lipschitz arcs. An arc only needs the differential equations
almost everywhere on its interior. The finitely many junctions cost no time. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace STLC

def Lip (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, a ≤ s → s ≤ t → t ≤ b → |f t - f s| ≤ C * (t - s)

variable {a b c d e : ℝ} {f g : ℝ → ℝ}

lemma Lip.ac (hab : a ≤ b) (hf : Lip f a b) : AC f a b := by
  obtain ⟨C, hc, hh⟩ := hf
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨C, hc⟩)
  rw [uIcc_of_le hab]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simp only [Real.dist_eq]
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh _ _ ht.1 h hs.2
  · rw [abs_sub_comm, abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh _ _ hs.1 h ht.2

lemma Lip.of_deriv {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ t ∈ Icc a b, ∃ v, HasDerivAt f v t ∧ |v| ≤ C) : Lip f a b := by
  refine ⟨C, hc, fun s t hs hst ht => ?_⟩
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hst), ← Real.norm_eq_abs]
  apply (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le _ _
    ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩
  · intro x hx
    obtain ⟨v, hv, hv'⟩ := hd x hx
    exact hv.differentiableAt
  · intro x hx
    obtain ⟨v, hv, hv'⟩ := hd x hx
    rw [hv.deriv, Real.norm_eq_abs]
    exact hv'

lemma Lip.shift (hf : Lip f a b) (s k z : ℝ) :
    Lip (fun t => z + k * f (a + (t - s))) s (s + (b - a)) := by
  obtain ⟨C, hc, h⟩ := hf
  refine ⟨|k| * C, by positivity, fun i j hi hij hj => ?_⟩
  dsimp only
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  have hh := h (a + (i - s)) (a + (j - s)) (by linarith) (by linarith) (by linarith)
  convert mul_le_mul_of_nonneg_left hh (abs_nonneg k) using 1
  ring

lemma Lip.shift_plain (hf : Lip f a b) (s : ℝ) :
    Lip (fun t => f (a + (t - s))) s (s + (b - a)) := by
  simpa using hf.shift s 1 0

lemma Lip.join (hf : Lip f a b) (hg : Lip g b c) (eq : f b = g b) :
    Lip (fun t => if t ≤ b then f t else g t) a c := by
  obtain ⟨C, hc, h₁⟩ := hf
  obtain ⟨D, hd, h₂⟩ := hg
  refine ⟨C + D, by positivity, fun s t hs hst ht => ?_⟩
  dsimp only
  by_cases htb : t ≤ b
  · rw [ite_eq_left htb, ite_eq_left (hst.trans htb)]
    exact (h₁ s t hs hst htb).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (by linarith))
  rw [ite_eq_right htb]
  by_cases hsb : s ≤ b
  · rw [ite_eq_left hsb]
    have hx := h₁ s b hs hsb le_rfl
    rw [eq] at hx
    have hy := h₂ b t le_rfl (le_of_not_ge htb) ht
    apply (abs_sub_le (g t) (g b) (f s)).trans
    nlinarith
  · rw [ite_eq_right hsb]
    exact (h₂ s t (le_of_not_ge hsb) hst ht).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (by linarith))

def Runs (p : ℝ → State) (t : ℝ) : Prop :=
  Step 0 (fun s => p s 0) (fun s => p s 1) (fun s => p s 2) (fun s => p s 3) t

lemma Runs.congr {p q : ℝ → State} {t : ℝ} (hp : Runs p t) (he : q =ᶠ[𝓝 t] p) :
    Runs q t := by
  obtain ⟨u, v, hu, hv, dx, dy, dh, dz⟩ := hp
  have hi (i : Fin 4) : (fun s => q s i) =ᶠ[𝓝 t] (fun s => p s i) :=
    he.mono (fun _ h => congrArg (fun y : State => y i) h)
  refine ⟨u, v, hu, hv, dx.congr_of_eventuallyEq (hi 0), ?_, dh.congr_of_eventuallyEq (hi 2), ?_⟩
  · simpa only [he.eq_of_nhds] using dy.congr_of_eventuallyEq (hi 1)
  · simpa only [he.eq_of_nhds, Pi.zero_apply] using dz.congr_of_eventuallyEq (hi 3)

def Arc (a b : ℝ) (p q : State) : Prop :=
  ∃ f : ℝ → State, f a = p ∧ f b = q ∧ (∀ i, Lip (fun t => f t i) a b) ∧
    ∀ᵐ t, t ∈ Ioo a b → Runs f t

lemma ae_avoid (b : ℝ) : ∀ᵐ t, t ≠ b := by
  rw [ae_iff]
  simp

lemma Arc.join {p q r : State} (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : Arc a b p q) (h₂ : Arc b c q r) : Arc a c p r := by
  obtain ⟨F, ha, hb, hF, hf⟩ := h₁
  obtain ⟨G, hb', hc, hG, hg⟩ := h₂
  let H := fun t => if t ≤ b then F t else G t
  refine ⟨H, by simp [H, hab, ha], ?_, ?_, ?_⟩
  · rcases hbc.eq_or_lt with he | he
    · subst c
      simp [H, hb, ← hb', hc]
    · simp [H, not_le.mpr he, hc]
  · intro i
    have hj := (hF i).join (hG i) (by rw [hb, hb'])
    convert hj using 1
    funext t
    simp only [H]
    split <;> rfl
  · filter_upwards [hf, hg, ae_avoid b] with t ht ht' hne hmem
    rcases hne.lt_or_gt with h | h
    · apply (ht ⟨hmem.1, h⟩).congr
      filter_upwards [gt_mem_nhds h] with s hs
      exact ite_eq_left (le_of_lt hs)
    · apply (ht' ⟨h, hmem.2⟩).congr
      filter_upwards [lt_mem_nhds h] with s hs
      exact ite_eq_right (not_le.mpr hs)

lemma Arc.reach {q : State} {T : ℝ} (hτ : a ∈ Icc (0 : ℝ) T)
    (ha : Arc 0 a 0 q) : q ∈ reachable X T := by
  obtain ⟨f, hf, hq, hl, hd⟩ := ha
  apply (reachable_iff (R := 0)).2
  refine ⟨a, hτ, ⟨fun t => f t 0, fun t => f t 1, fun t => f t 2, fun t => f t 3,
    by simp [hf], by simp [hf], by simp [hf], by simp [hf],
    (hl 0).ac hτ.1, (hl 1).ac hτ.1, (hl 2).ac hτ.1, (hl 3).ac hτ.1, ?_⟩,
    (pack _).trans hq⟩
  filter_upwards [hd, ae_avoid 0, ae_avoid a] with t ht h₁ h₂ hmem
  exact ht ⟨lt_of_le_of_ne hmem.1 (Ne.symm h₁), lt_of_le_of_ne hmem.2 h₂⟩

abbrev Triple := ℝ × ℝ × ℝ

def stateAt (p : Triple) (θ z : ℝ) : State := point p.1 (θ * p.2.1) (θ * p.2.2) z

/-- We store a displacement with all its translates in time and height,
and with the exact quadratic scaling available in the double integrator. -/
def Leg (p q : Triple) (D Z : ℝ) : Prop :=
  0 ≤ D ∧ ∀ s z θ : ℝ, |θ| ≤ 1 →
    Arc s (s + D) (stateAt p θ z) (stateAt q θ (z + θ ^ 2 * Z))

lemma Leg.join {p q r : Triple} {D Z E W : ℝ}
    (h₁ : Leg p q D Z) (h₂ : Leg q r E W) : Leg p r (D + E) (Z + W) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun s z θ hθ => ?_⟩
  rw [← add_assoc, mul_add, ← add_assoc]
  exact Arc.join (le_add_of_nonneg_right h₁.1) (le_add_of_nonneg_right h₂.1)
    (h₁.2 s z θ hθ) (h₂.2 (s + D) _ θ hθ)

lemma Leg.scaled_loop {D Z θ : ℝ} (hl : Leg 0 0 D Z) (hθ : |θ| ≤ 1) :
    Leg 0 0 D (θ ^ 2 * Z) := by
  refine ⟨hl.1, fun s z u hu => ?_⟩
  have hm : |u * θ| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hu hθ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  simpa [stateAt, mul_pow, mul_assoc] using hl.2 s z (u * θ) hm

lemma Leg.reach {D Z T x y h : ℝ} (hl : Leg 0 (x, y, h) D Z) (ht : D ≤ T) :
    point x y h Z ∈ reachable X T := by
  apply Arc.reach (a := D) ⟨hl.1, ht⟩
  simpa [stateAt] using hl.2 0 0 1 (by norm_num)

end STLC
