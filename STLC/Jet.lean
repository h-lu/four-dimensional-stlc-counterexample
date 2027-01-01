module

public import STLC.Model

@[expose] public section

/-! Analyticity, equilibrium, and the complete finite jet of the perturbation. -/

noncomputable section
namespace STLC

private lemma analytic_coord (p : State) (i : Fin 4) :
    AnalyticAt ℝ (fun q : State => q i) p :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : State →L[ℝ] ℝ).analyticAt p

private theorem analytic_fields (R : ℝ → ℝ) (h0 : R 0 = 0)
    (ha : ∀ p : State, AnalyticAt ℝ (fun q : State => R (q 0)) p) :
    analyticSystem (fields R) := by
  constructor
  · intro i
    fin_cases i <;> simp [fields, qp, qm, h0]
  intro j i p
  have ap : AnalyticAt ℝ (fun q : State => qp (q 0) (q 1) (q 2)) p :=
    ((analyticAt_const.fun_mul (analytic_coord p 0)).fun_mul (analytic_coord p 2)).fun_add
      (analytic_coord p 1)
  have am : AnalyticAt ℝ (fun q : State => qm (q 0) (q 1) (q 2)) p :=
    ((analyticAt_const.fun_mul (analytic_coord p 0)).fun_mul (analytic_coord p 2)).fun_add
      (analyticAt_const.fun_mul (analytic_coord p 1))
  fin_cases j <;> fin_cases i <;> first
    | exact analyticAt_const
    | exact analytic_coord p 2
    | exact ((analyticAt_const.fun_mul ((ap.fun_pow 2).fun_add (am.fun_pow 2))).fun_sub
        (((analytic_coord p 0).fun_pow 2).fun_mul ((analytic_coord p 1).fun_pow 2))).fun_add (ha p)
    | exact analyticAt_const.fun_mul ((ap.fun_pow 2).fun_sub (am.fun_pow 2))

theorem analytic_X : analyticSystem X :=
  analytic_fields 0 rfl (fun _ => analyticAt_const)

theorem analytic_Y {k : ℕ} (hk : 1 ≤ k) : analyticSystem (Y k) :=
  analytic_fields (fun x => x ^ (2 * k)) (zero_pow (by omega))
    (fun p => (analytic_coord p 0).fun_pow _)

/-- In the Leibniz bound either the linear factor is evaluated at zero,
or the other factor is differentiated strictly fewer times than its degree. -/
private theorem vanish (m n : ℕ) (hn : n < m) :
    iteratedFDeriv ℝ n (fun p : State => p 0 ^ m) 0 = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    have hc : ContDiff ℝ n (fun p : State => p 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) : State →L[ℝ] ℝ).contDiff
    simp_rw [pow_succ]
    apply norm_le_zero_iff.mp
    apply (norm_iteratedFDeriv_mul_le (hc.pow m) hc 0 (n := n) le_rfl).trans
    apply Finset.sum_nonpos
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases hin : i < m
    · rw [ih i hin, norm_zero, mul_zero, zero_mul]
    · rw [show n - i = 0 by omega, norm_iteratedFDeriv_zero]
      simp

private lemma jet_component (f g : State → ℝ) (n : ℕ)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (h : iteratedFDeriv ℝ n g 0 = 0) :
    iteratedFDeriv ℝ n (f + g) 0 = iteratedFDeriv ℝ n f 0 := by
  rw [iteratedFDeriv_add_apply hf.contDiffAt hg.contDiffAt, h, add_zero]

private lemma fields_agree (k : ℕ) (j : Fin 3) (i : Fin 4) :
    (j = 0 ∧ i = 3) ∨ Y k j i = X j i := by
  fin_cases j <;> fin_cases i <;> simp [X, Y, fields]

theorem jet_Y {N k : ℕ} (hk : N < 2 * k) : sameJet N (Y k) X := by
  intro j i n hn
  rcases fields_agree k j i with ⟨rfl, rfl⟩ | he
  · have eq : Y k 0 3 = X 0 3 + (fun p : State => p 0 ^ (2 * k)) := by
      funext p
      simp [X, Y, fields]
    rw [eq]
    exact jet_component _ _ _ (analytic_X.2 0 3 0) ((analytic_coord 0 0).fun_pow _)
      (vanish _ _ (lt_of_le_of_lt hn hk))
  · rw [he]

end STLC
