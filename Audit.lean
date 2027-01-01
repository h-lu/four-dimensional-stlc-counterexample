module

public import Paper
public import STLC

@[expose] public section

/-! Independent type check against the vector formulation. In particular
the witness for the trajectory, the controls and the duration are unchanged
in either direction of the endpoint-set equivalence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Paper

private def proj (i : Fin 4) : E →L[ℝ] ℝ := EuclideanSpace.proj i

private lemma expand (z : E) :
    z 0 • coordVec 0 + z 1 • coordVec 1 + z 2 • coordVec 2 + z 3 • coordVec 3 = z := by
  ext i
  fin_cases i <;> simp [coordVec]

private lemma coords_ac {p : ℝ → E} {τ : ℝ} :
    AbsolutelyContinuousOnInterval p 0 τ ↔
      ∀ i, AbsolutelyContinuousOnInterval (fun t => p t i) 0 τ := by
  constructor
  · exact fun h i => (proj i).lipschitzWith.comp_absolutelyContinuousOnInterval h
  intro h
  have hi (i : Fin 4) : AbsolutelyContinuousOnInterval (fun t => p t i • coordVec i) 0 τ :=
    (h i).smul contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  exact (((hi 0).add (hi 1)).add (hi 2) |>.add (hi 3)).congr (fun t _ => expand (p t))

private lemma coords_deriv {p : ℝ → E} {v : E} {t : ℝ} :
    HasDerivAt p v t ↔ ∀ i, HasDerivAt (fun r => p r i) (v i) t := by
  constructor
  · exact fun h i => (proj i).hasFDerivAt.comp_hasDerivAt t h
  intro h
  have hi (i : Fin 4) := (h i).smul_const (coordVec i)
  have hd := (((hi 0).add (hi 1)).add (hi 2)).add (hi 3)
  rw [expand] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall (fun r => (expand (p r)).symm))

private lemma coords_analytic {f : E → E} {x : E}
    (h : ∀ i, AnalyticAt ℝ (fun p => f p i) x) : AnalyticAt ℝ f x := by
  have hi (i : Fin 4) : AnalyticAt ℝ (fun p => f p i • coordVec i) x :=
    (h i).fun_smul analyticAt_const
  have ha := (((hi 0).fun_add (hi 1)).fun_add (hi 2)).fun_add (hi 3)
  simpa only [expand] using ha

def components (F : Fields) : STLC.System := fun j i p => F j p i

theorem fields_X : components X = STLC.X := by
  funext j i p
  fin_cases j <;> fin_cases i <;>
    simp [components, X, X₀, X₁, X₂, vec, qPlus, qMinus, STLC.X, STLC.fields, STLC.qp, STLC.qm] <;>
    ring

theorem fields_Y (k : ℕ) : components (Y k) = STLC.Y k := by
  funext j i p
  fin_cases j <;> fin_cases i <;>
    simp [components, Y, X₀, X₁, X₂, vec, ez, qPlus, qMinus, STLC.Y, STLC.fields, STLC.qp, STLC.qm] <;>
    ring

/-- Directly evaluate the vector fields, independently of the proof's cost function. -/
theorem equations (p : E) (u v : ℝ) :
    X 0 p + u • X 1 p + v • X 2 p =
    vec u (p 2) v ((1 + u) / 2 * qPlus p ^ 2 + (1 - u) / 2 * qMinus p ^ 2 - (p 0) ^ 2 * (p 1) ^ 2) := by
  ext i
  fin_cases i <;> simp [X, X₀, X₁, X₂, vec]
  ring

theorem perturbation (p : E) (u v : ℝ) (k : ℕ) :
    Y k 0 p + u • Y k 1 p + v • Y k 2 p =
    vec u (p 2) v ((1 + u) / 2 * qPlus p ^ 2 + (1 - u) / 2 * qMinus p ^ 2 -
      (p 0) ^ 2 * (p 1) ^ 2 + (p 0) ^ (2 * k)) := by
  ext i
  fin_cases i <;> simp [Y, X₀, X₁, X₂, vec, ez]
  ring

theorem endpoints_eq (F : Fields) (T : ℝ) :
    endpoints F T = STLC.reachable (components F) T := by
  ext q
  constructor
  · rintro ⟨τ, h0, hT, p, w, hp, hp0, hpτ, hw, hod⟩
    refine ⟨τ, ⟨h0, hT⟩, p, fun t => (w t).1, fun t => (w t).2,
      ⟨hp0, coords_ac.mp hp, hw.aemeasurable.fst, hw.aemeasurable.snd, ?_⟩, hpτ⟩
    filter_upwards [hod] with t ht
    exact ⟨abs_le.mpr ht.1.1, abs_le.mpr ht.1.2, coords_deriv.mp ht.2⟩
  · rintro ⟨τ, ⟨h0, hT⟩, p, u, v, ⟨hp0, hp, hu, hv, hod⟩, hpτ⟩
    refine ⟨τ, h0, hT, p, fun t => (u t, v t), coords_ac.mpr hp, hp0, hpτ,
      (hu.prodMk hv).nullMeasurable, ?_⟩
    filter_upwards [hod] with t ht
    exact ⟨⟨abs_le.mp ht.1, abs_le.mp ht.2.1⟩, coords_deriv.mpr ht.2.2⟩

theorem endpoints_X (T : ℝ) : endpoints X T = STLC.reachable STLC.X T := by
  rw [endpoints_eq, fields_X]

theorem endpoints_Y (k : ℕ) (T : ℝ) : endpoints (Y k) T = STLC.reachable (STLC.Y k) T := by
  rw [endpoints_eq, fields_Y]

private lemma analytic_of_coords {F : Fields} (ha : STLC.analyticSystem (components F)) :
    analytic F :=
  ⟨PiLp.ext ha.1, fun j p => coords_analytic (fun i => ha.2 j i p)⟩

theorem mixed_eq {f : E → E} (hf : ∀ p, AnalyticAt ℝ f p)
    (n : ℕ) (i : Fin n → Fin 4) (p : E) :
    mixed n i f p = iteratedFDeriv ℝ n f p (fun k => coordVec (i k)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) p :=
      ((hf p).contDiffAt (n := ↑(n + 1))).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    change deriv (fun t : ℝ => mixed n (Fin.tail i) f (p + t • coordVec (i 0))) 0 = _
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp_rw [ih]
    let d : E := coordVec (i 0)
    let a : ℝ → E := fun t => p + t • d
    have ha : HasDerivAt a d 0 := by
      simpa only [a, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add p
    let F := fun y => iteratedFDeriv ℝ n f y (fun k => coordVec (Fin.tail i k))
    have hF : HasFDerivAt F (fderiv ℝ F p) (a 0) := by
      rw [show a 0 = p by simp [a]]
      exact (hd.continuousMultilinear_apply_const _).hasFDerivAt
    exact (hF.comp_hasDerivAt 0 ha).deriv

theorem ball_iff (p : E) {r : ℝ} (hr : 0 < r) :
    p ∈ Metric.ball (0 : E) r ↔
      (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 < r ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg p) hr.le,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma vector_jets {G F : Fields} {N : ℕ} (hg : analytic G) (hf : analytic F)
    (hj : STLC.sameJet N (components G) (components F)) : jets N G F := by
  intro j n hn idx
  rw [mixed_eq (hg.2 j), mixed_eq (hf.2 j)]
  suffices h : iteratedFDeriv ℝ n (G j) 0 = iteratedFDeriv ℝ n (F j) 0 by rw [h]
  apply ContinuousMultilinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  have h := hj j i n hn
  change iteratedFDeriv ℝ n (proj i ∘ G j) 0 = iteratedFDeriv ℝ n (proj i ∘ F j) 0 at h
  rw [(proj i).iteratedFDeriv_comp_left (hg.2 j 0).contDiffAt le_rfl,
    (proj i).iteratedFDeriv_comp_left (hf.2 j 0).contDiffAt le_rfl] at h
  exact congrArg (fun A => A v) h

theorem check11 : statement11 := by
  obtain ⟨hX, hc, hy, hj, hw⟩ := STLC.theorem_1_1
  have hx : analytic X := analytic_of_coords (by rw [fields_X]; exact hX)
  have hY (k : ℕ) (hk : 1 ≤ k) : analytic (Y k) :=
    analytic_of_coords (by rw [fields_Y]; exact (hy k hk).1)
  have no (k : ℕ) (h : ¬STLC.controllable (STLC.Y k)) : ¬stlc (Y k) := by
    unfold stlc
    simp_rw [endpoints_Y]
    exact h
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · unfold stlc
    simp_rw [endpoints_X]
    exact hc
  · intro k hk
    refine ⟨hY k hk, ?_⟩
    simp_rw [endpoints_Y]
    exact (hy k hk).2
  · intro N k hk
    exact ⟨vector_jets (hY k (by omega)) hx (by rw [fields_X, fields_Y]; exact (hj N k hk).1),
      no k (hj N k hk).2⟩
  · intro N
    obtain ⟨k, hk, hn, _, hs, hnc⟩ := hw N
    exact ⟨k, hk, hn, hY k hk, vector_jets (hY k hk) hx (by rw [fields_X, fields_Y]; exact hs),
      no k hnc⟩

theorem b_eq : b = STLC.b := by
  funext T
  unfold b STLC.b
  rw [endpoints_X]

theorem d_eq : d = STLC.d := by
  have he : ez = STLC.ez := by
    ext i
    fin_cases i <;> simp [ez, vec, STLC.ez]
  funext T
  unfold d STLC.d
  rw [endpoints_X, he]

theorem radii {T : ℝ} (ht : 0 < T) : 0 < b T ∧ b T ≤ d T ∧ 0 < d T := by
  rw [b_eq, d_eq]
  exact STLC.radii_positive ht

theorem check12 : statement12 := by
  unfold statement12
  rw [b_eq, d_eq]
  exact STLC.theorem_1_2

end Paper
