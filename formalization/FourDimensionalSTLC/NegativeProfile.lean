import FourDimensionalSTLC.Gluing
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
namespace FourDimensionalSTLC
open MeasureTheory Set
noncomputable section

def pg (s : ℝ) : ℝ := 3*s^2 - 2*s^3
def pg1 (s : ℝ) : ℝ := 6*s - 6*s^2
def pg2 (s : ℝ) : ℝ := 6 - 12*s
def pY (β b L x : ℝ) : ℝ := β * x^(-1/2 : ℝ) * pg (Real.log (x/b)/L)
def pH (β b L x : ℝ) : ℝ := β * x^(-3/2 : ℝ) * (-pg (Real.log (x/b)/L)/2 + pg1 (Real.log (x/b)/L)/L)
def pV (β b L x : ℝ) : ℝ := β * x^(-5/2 : ℝ) *
  (3*pg (Real.log (x/b)/L)/4 - 2*pg1 (Real.log (x/b)/L)/L + pg2 (Real.log (x/b)/L)/L^2)

lemma log_outer_ratio {a L : ℝ} (ha : 0 < a) :
    Real.log (a / (a * Real.exp (-L))) = L := by
  have hratio : a / (a * Real.exp (-L)) = Real.exp L := by
    field_simp [ha.ne']
    rw [← Real.exp_add]
    simp
  rw [hratio, Real.log_exp]

lemma pY_at_cutoff {β b L : ℝ} (hb : 0 < b) : pY β b L b = 0 := by
  simp [pY, pg]

lemma pH_at_cutoff {β b L : ℝ} (hb : 0 < b) (hL : L ≠ 0) : pH β b L b = 0 := by
  simp [pH, pg, pg1]

lemma pY_at_outer {β b L a : ℝ} (ha : 0 < a) (hL : L ≠ 0)
    (hlog : Real.log (a / b) = L) :
    pY β b L a = β * a^((-1 : ℝ)/2) := by
  simp [pY, pg, hlog, hL]
  ring

lemma pH_at_outer {β b L a : ℝ} (ha : 0 < a) (hL : L ≠ 0)
    (hlog : Real.log (a / b) = L) :
    pH β b L a = -β * a^((-3 : ℝ)/2) / 2 := by
  simp [pH, pg, pg1, hlog, hL]
  ring

lemma pg_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ pg s ∧ pg s ≤ 1 := by
  have h0 : pg s = s^2 * (3 - 2*s) := by dsimp [pg]; ring
  have h1 : 1 - pg s = (1-s)^2 * (1+2*s) := by dsimp [pg]; ring
  constructor
  · rw [h0]
    apply mul_nonneg (sq_nonneg s)
    linarith
  · have hh : 0 ≤ 1 - pg s := by
      rw [h1]
      positivity
    linarith

lemma pg1_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ pg1 s ∧ pg1 s ≤ (3/2 : ℝ) := by
  have h0 : pg1 s = 6*s*(1-s) := by dsimp [pg1]; ring
  rw [h0]
  have hsq : 0 ≤ (s - 1/2)^2 := sq_nonneg _
  constructor
  · positivity
  · nlinarith

lemma pg2_abs_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |pg2 s| ≤ 6 := by
  dsimp [pg2]
  rw [abs_le]
  constructor <;> nlinarith

private lemma profile_log_continuousOn {b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) : ContinuousOn (fun x : ℝ => Real.log (x / b) / L) (Icc b a) := by
  have hdiv : ContinuousOn (fun x : ℝ => x / b) (Icc b a) :=
    continuousOn_id.div continuousOn_const (by intro x hx; exact hb.ne')
  have hlog : ContinuousOn (fun x : ℝ => Real.log (x / b)) (Icc b a) := by
    apply hdiv.log
    intro x hx
    exact ne_of_gt (div_pos (lt_of_lt_of_le hb hx.1) hb)
  exact hlog.div continuousOn_const (by intro x hx; exact hL)

lemma pY_continuousAt {β b L x : ℝ} (hb : 0 < b) (hL : L ≠ 0) (hx : 0 < x) :
    ContinuousAt (fun r => pY β b L r) x := by
  have hs : ContinuousAt (fun r : ℝ => Real.log (r / b) / L) x := by
    have hdiv : ContinuousAt (fun r : ℝ => r / b) x :=
      continuousAt_id.div continuousAt_const (by exact hb.ne')
    have hlog := hdiv.log (ne_of_gt (div_pos hx hb))
    exact hlog.div continuousAt_const (by exact hL)
  have hp : ContinuousAt (fun r : ℝ => r ^ ((-1 : ℝ)/2)) x :=
    Real.continuousAt_rpow_const x _ (Or.inl hx.ne')
  have hpg : ContinuousAt pg (Real.log (x/b)/L) := by
    unfold pg
    fun_prop
  have hcomp : ContinuousAt (fun r => pg (Real.log (r / b) / L)) x := by
    simpa [Function.comp_def] using hpg.comp_of_eq hs rfl
  have hc : ContinuousAt (fun _ : ℝ => β) x := continuousAt_const
  unfold pY
  convert (hc.mul hp).mul hcomp using 1

lemma pH_continuousAt {β b L x : ℝ} (hb : 0 < b) (hL : L ≠ 0) (hx : 0 < x) :
    ContinuousAt (fun r => pH β b L r) x := by
  have hs : ContinuousAt (fun r : ℝ => Real.log (r / b) / L) x := by
    have hdiv : ContinuousAt (fun r : ℝ => r / b) x :=
      continuousAt_id.div continuousAt_const (by exact hb.ne')
    have hlog := hdiv.log (ne_of_gt (div_pos hx hb))
    exact hlog.div continuousAt_const (by exact hL)
  have hp : ContinuousAt (fun r : ℝ => r ^ ((-3 : ℝ)/2)) x :=
    Real.continuousAt_rpow_const x _ (Or.inl hx.ne')
  have hpg : ContinuousAt pg (Real.log (x/b)/L) := by
    unfold pg
    fun_prop
  have hpg1 : ContinuousAt pg1 (Real.log (x/b)/L) := by
    unfold pg1
    fun_prop
  have hg : ContinuousAt (fun r => pg (Real.log (r / b) / L)) x := by
    simpa [Function.comp_def] using hpg.comp_of_eq hs rfl
  have hg1 : ContinuousAt (fun r => pg1 (Real.log (r / b) / L)) x := by
    simpa [Function.comp_def] using hpg1.comp_of_eq hs rfl
  have hB : ContinuousAt
      (fun r => -pg (Real.log (r / b) / L) / 2 + pg1 (Real.log (r / b) / L) / L) x :=
    (hg.neg.div_const 2).add (hg1.div_const L)
  have hc : ContinuousAt (fun _ : ℝ => β) x := continuousAt_const
  unfold pH
  convert (hc.mul hp).mul hB using 1

lemma pY_continuousOn {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) : ContinuousOn (fun x => pY β b L x) (Icc b a) := by
  have hs := profile_log_continuousOn hb hL ha
  have hpow : ContinuousOn (fun x : ℝ => x ^ ((-1 : ℝ)/2)) (Icc b a) := by
    apply continuousOn_id.rpow_const
    intro x hx
    exact Or.inl (ne_of_gt (lt_of_lt_of_le hb hx.1))
  have hpg : ContinuousOn pg Set.univ := by
    unfold pg
    fun_prop
  have hcomp : ContinuousOn (fun x => pg (Real.log (x / b) / L)) (Icc b a) := by
    simpa [Function.comp_def] using hpg.comp hs (by intro x hx; simp)
  have hc : ContinuousOn (fun _ : ℝ => β) (Icc b a) := continuousOn_const
  unfold pY
  convert (hc.mul hpow).mul hcomp using 1

lemma pH_continuousOn {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) : ContinuousOn (fun x => pH β b L x) (Icc b a) := by
  have hs := profile_log_continuousOn hb hL ha
  have hpow : ContinuousOn (fun x : ℝ => x ^ ((-3 : ℝ)/2)) (Icc b a) := by
    apply continuousOn_id.rpow_const
    intro x hx
    exact Or.inl (ne_of_gt (lt_of_lt_of_le hb hx.1))
  have hpg : ContinuousOn pg Set.univ := by
    unfold pg
    fun_prop
  have hpg1 : ContinuousOn pg1 Set.univ := by
    unfold pg1
    fun_prop
  have hg : ContinuousOn (fun x => pg (Real.log (x / b) / L)) (Icc b a) := by
    simpa [Function.comp_def] using hpg.comp hs (by intro x hx; simp)
  have hg1 : ContinuousOn (fun x => pg1 (Real.log (x / b) / L)) (Icc b a) := by
    simpa [Function.comp_def] using hpg1.comp hs (by intro x hx; simp)
  have hB : ContinuousOn
      (fun x => -pg (Real.log (x / b) / L) / 2 + pg1 (Real.log (x / b) / L) / L)
      (Icc b a) := (hg.neg.div_const 2).add (hg1.div_const L)
  have hc : ContinuousOn (fun _ : ℝ => β) (Icc b a) := continuousOn_const
  unfold pH
  convert (hc.mul hpow).mul hB using 1

lemma pV_continuousOn {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) : ContinuousOn (fun x => pV β b L x) (Icc b a) := by
  have hs := profile_log_continuousOn hb hL ha
  have hpow : ContinuousOn (fun x : ℝ => x ^ ((-5 : ℝ)/2)) (Icc b a) := by
    apply continuousOn_id.rpow_const
    intro x hx
    exact Or.inl (ne_of_gt (lt_of_lt_of_le hb hx.1))
  have hpg : ContinuousOn pg Set.univ := by
    unfold pg
    fun_prop
  have hpg1 : ContinuousOn pg1 Set.univ := by
    unfold pg1
    fun_prop
  have hpg2 : ContinuousOn pg2 Set.univ := by
    unfold pg2
    fun_prop
  have hg : ContinuousOn (fun x => pg (Real.log (x / b) / L)) (Icc b a) := by
    simpa [Function.comp_def] using hpg.comp hs (by intro x hx; simp)
  have hg1 : ContinuousOn (fun x => pg1 (Real.log (x / b) / L)) (Icc b a) := by
    simpa [Function.comp_def] using hpg1.comp hs (by intro x hx; simp)
  have hg2 : ContinuousOn (fun x => pg2 (Real.log (x / b) / L)) (Icc b a) := by
    simpa [Function.comp_def] using hpg2.comp hs (by intro x hx; simp)
  have hB : ContinuousOn
      (fun x => 3*pg (Real.log (x / b) / L)/4 -
        2*pg1 (Real.log (x / b) / L)/L +
        pg2 (Real.log (x / b) / L)/L^2) (Icc b a) := by
    fun_prop
  have hc : ContinuousOn (fun _ : ℝ => β) (Icc b a) := continuousOn_const
  unfold pV
  convert (hc.mul hpow).mul hB using 1

private lemma profile_log_contDiffOn {b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) :
    ContDiffOn ℝ 1 (fun x : ℝ => Real.log (x / b) / L) (Icc b a) := by
  let S : Set ℝ := Icc b a
  have hid : ContDiffOn ℝ 1 (fun x : ℝ => x) S := contDiffOn_id
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ => b) S := contDiffOn_const
  have hdiv : ContDiffOn ℝ 1 (fun x : ℝ => x / b) S :=
    hid.div hc (by intro x hx; exact hb.ne')
  have hlog : ContDiffOn ℝ 1 (fun x : ℝ => Real.log (x / b)) S := by
    apply hdiv.log
    intro x hx
    exact ne_of_gt (div_pos (lt_of_lt_of_le hb hx.1) hb)
  have hLconst : ContDiffOn ℝ 1 (fun _ : ℝ => L) S := contDiffOn_const
  dsimp [S] at *
  exact hlog.div hLconst (by intro x hx; exact hL)

lemma pY_contDiffOn {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) : ContDiffOn ℝ 1 (fun x => pY β b L x) (Icc b a) := by
  let S : Set ℝ := Icc b a
  have hs := profile_log_contDiffOn hb hL ha
  have hpow : ContDiffOn ℝ 1 (fun x : ℝ => x ^ ((-1 : ℝ)/2)) S := by
    apply contDiffOn_id.rpow_const_of_ne
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hb hx.1)
  have hpg : ContDiffOn ℝ 1 pg Set.univ := by
    unfold pg
    fun_prop
  have hcomp : ContDiffOn ℝ 1
      (fun x => pg (Real.log (x / b) / L)) S := by
    simpa [Function.comp_def] using hpg.comp hs (by intro x hx; simp)
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ => β) S := contDiffOn_const
  dsimp [S] at *
  unfold pY
  exact (hc.mul hpow).mul hcomp

lemma pH_contDiffOn {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) : ContDiffOn ℝ 1 (fun x => pH β b L x) (Icc b a) := by
  let S : Set ℝ := Icc b a
  have hs := profile_log_contDiffOn hb hL ha
  have hpow : ContDiffOn ℝ 1 (fun x : ℝ => x ^ ((-3 : ℝ)/2)) S := by
    apply contDiffOn_id.rpow_const_of_ne
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hb hx.1)
  have hpg : ContDiffOn ℝ 1 pg Set.univ := by
    unfold pg
    fun_prop
  have hpg1 : ContDiffOn ℝ 1 pg1 Set.univ := by
    unfold pg1
    fun_prop
  have hg : ContDiffOn ℝ 1
      (fun x => pg (Real.log (x / b) / L)) S := by
    simpa [Function.comp_def] using hpg.comp hs (by intro x hx; simp)
  have hg1 : ContDiffOn ℝ 1
      (fun x => pg1 (Real.log (x / b) / L)) S := by
    simpa [Function.comp_def] using hpg1.comp hs (by intro x hx; simp)
  have hB : ContDiffOn ℝ 1
      (fun x => -pg (Real.log (x / b) / L) / 2 +
        pg1 (Real.log (x / b) / L) / L) S := by
    exact (hg.neg.div_const 2).add (hg1.div_const L)
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ => β) S := contDiffOn_const
  dsimp [S] at *
  unfold pH
  exact (hc.mul hpow).mul hB

lemma pV_contDiffOn {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) : ContDiffOn ℝ 1 (fun x => pV β b L x) (Icc b a) := by
  let S : Set ℝ := Icc b a
  have hs := profile_log_contDiffOn hb hL ha
  have hpow : ContDiffOn ℝ 1 (fun x : ℝ => x ^ ((-5 : ℝ)/2)) S := by
    apply contDiffOn_id.rpow_const_of_ne
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hb hx.1)
  have hpg : ContDiffOn ℝ 1 pg Set.univ := by
    unfold pg
    fun_prop
  have hpg1 : ContDiffOn ℝ 1 pg1 Set.univ := by
    unfold pg1
    fun_prop
  have hpg2 : ContDiffOn ℝ 1 pg2 Set.univ := by
    unfold pg2
    fun_prop
  have hg : ContDiffOn ℝ 1
      (fun x => pg (Real.log (x / b) / L)) S := by
    simpa [Function.comp_def] using hpg.comp hs (by intro x hx; simp)
  have hg1 : ContDiffOn ℝ 1
      (fun x => pg1 (Real.log (x / b) / L)) S := by
    simpa [Function.comp_def] using hpg1.comp hs (by intro x hx; simp)
  have hg2 : ContDiffOn ℝ 1
      (fun x => pg2 (Real.log (x / b) / L)) S := by
    simpa [Function.comp_def] using hpg2.comp hs (by intro x hx; simp)
  have hB : ContDiffOn ℝ 1
      (fun x => 3*pg (Real.log (x / b) / L)/4 -
        2*pg1 (Real.log (x / b) / L)/L +
        pg2 (Real.log (x / b) / L)/L^2) S := by
    fun_prop
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ => β) S := contDiffOn_const
  dsimp [S] at *
  unfold pV
  exact (hc.mul hpow).mul hB

lemma pY_qPlus {β b L x : ℝ} (hb : 0 < b) (hL : L ≠ 0) (hx : 0 < x) :
    2 * x * pH β b L x + pY β b L x =
      2 * β * x^((-1 : ℝ)/2) * pg1 (Real.log (x/b)/L) / L := by
  unfold pY pH
  have hxpow : x ^ ((-1 : ℝ)/2) = x ^ ((-3 : ℝ)/2) * x := by
    calc
      x ^ ((-1 : ℝ)/2) = x ^ (((-3 : ℝ)/2) + 1) := by congr 1 <;> norm_num
      _ = x ^ ((-3 : ℝ)/2) * x ^ (1 : ℝ) := by rw [Real.rpow_add hx]
      _ = x ^ ((-3 : ℝ)/2) * x := by rw [Real.rpow_one]
  rw [hxpow]
  field_simp [hL, hx.ne']
  ring

lemma pY_qPlus_sq {β b L x : ℝ} (hb : 0 < b) (hL : L ≠ 0) (hx : 0 < x) :
    (2 * x * pH β b L x + pY β b L x)^2 =
      4 * β^2 * x^((-1 : ℝ)) * pg1 (Real.log (x/b)/L)^2 / L^2 := by
  rw [pY_qPlus hb hL hx]
  have hxpow : x ^ ((-1 : ℝ)/2) * x ^ ((-1 : ℝ)/2) = x ^ ((-1 : ℝ)) := by
    rw [← Real.rpow_add hx]
    norm_num
  have hsq :
      (2 * β * x^((-1 : ℝ)/2) * pg1 (Real.log (x/b)/L) / L)^2 =
        4 * β^2 *
          (x^((-1 : ℝ)/2) * x^((-1 : ℝ)/2)) *
          pg1 (Real.log (x/b)/L)^2 / L^2 := by
    ring
  rw [hsq, hxpow]

lemma pY_neg_square {β b L x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    x^2 * (pY β b L x)^2 = β^2 * x * pg (Real.log (x/b)/L)^2 := by
  unfold pY
  have hxpow : x ^ ((-1 : ℝ)/2) * x ^ ((-1 : ℝ)/2) = x ^ ((-1 : ℝ)) := by
    rw [← Real.rpow_add hx]
    norm_num
  have hsq :
      x^2 * (β * x^((-1 : ℝ)/2) * pg (Real.log (x/b)/L))^2 =
        β^2 * (x*x) *
          (x^((-1 : ℝ)/2) * x^((-1 : ℝ)/2)) *
          pg (Real.log (x/b)/L)^2 := by
    ring
  rw [hsq, hxpow, Real.rpow_neg_one]
  field_simp [hx.ne']

def outerGainIntegrand (β b L x : ℝ) : ℝ :=
  (2 * x * pH β b L x + pY β b L x)^2 -
    x^2 * (pY β b L x)^2

lemma outerGainIntegrand_formula {β b L x : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (hx : 0 < x) :
    outerGainIntegrand β b L x =
      4 * β^2 * x^((-1 : ℝ)) * pg1 (Real.log (x/b)/L)^2 / L^2 -
        β^2 * x * pg (Real.log (x/b)/L)^2 := by
  unfold outerGainIntegrand
  rw [pY_qPlus_sq hb hL hx, pY_neg_square hb hx]

lemma outerGainIntegrand_continuousOn {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) :
    ContinuousOn (outerGainIntegrand β b L) (Icc b a) := by
  have hy := pY_continuousOn (β := β) hb hL ha
  have hh := pH_continuousOn (β := β) hb hL ha
  have hq : ContinuousOn
      (fun x => 2 * x * pH β b L x + pY β b L x) (Icc b a) := by
    fun_prop
  unfold outerGainIntegrand
  exact hq.pow 2 |>.sub ((continuousOn_id.pow 2).mul (hy.pow 2))

lemma outerGainIntegrand_intervalIntegrable {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) :
    IntervalIntegrable (outerGainIntegrand β b L) volume b a := by
  have hc : ContinuousOn (outerGainIntegrand β b L) (uIcc b a) := by
    simpa [uIcc_of_le ha] using
      (outerGainIntegrand_continuousOn (β := β) hb hL ha)
  exact hc.intervalIntegrable

def outerGain (β b L a : ℝ) : ℝ :=
  ∫ x in b..a, outerGainIntegrand β b L x

lemma outerGain_zero {β b L : ℝ} : outerGain β b L b = 0 := by
  simp [outerGain]

lemma pg_endpoint_values : pg 0 = 0 ∧ pg 1 = 1 ∧ pg1 0 = 0 ∧ pg1 1 = 0 := by
  norm_num [pg, pg1]

def turnProfile (r : ℝ) : ℝ := -1/2 + 6*r - (15/2 : ℝ)*r^2
def turnProfileDeriv (r : ℝ) : ℝ := 6 - 15*r

lemma turnProfile_deriv (r : ℝ) :
    HasDerivAt turnProfile (turnProfileDeriv r) r := by
  have h := (hasDerivAt_const r (-1/2 : ℝ)).add
      (((hasDerivAt_const r (6 : ℝ)).mul (hasDerivAt_id r)).sub
        ((hasDerivAt_const r (15/2 : ℝ)).mul ((hasDerivAt_id r).pow 2)))
  convert h using 1
  · funext s
    simp [turnProfile, Function.id_def]
    ring
  · simp [turnProfileDeriv, Function.id_def]
    ring

lemma turnProfile_values :
    turnProfile 0 = -1/2 ∧ turnProfile 1 = -2 ∧
      ∫ r in (0 : ℝ)..1, turnProfile r = 0 := by
  constructor
  · norm_num [turnProfile]
  constructor
  · norm_num [turnProfile]
  · have hder : ∀ r ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => -1/2*s + 3*s^2 - (5/2 : ℝ)*s^3)
          (turnProfile r) r := by
      intro r hr
      have h := ((hasDerivAt_const r (-1/2 : ℝ)).mul (hasDerivAt_id r)).add
        (((hasDerivAt_const r (3 : ℝ)).mul ((hasDerivAt_id r).pow 2)).sub
          ((hasDerivAt_const r (5/2 : ℝ)).mul ((hasDerivAt_id r).pow 3)))
      convert h using 1
      · funext s
        simp [Function.id_def]
        ring
      · simp [turnProfile, Function.id_def]
        ring
    have hc : ContinuousOn (fun r : ℝ => turnProfile r) (uIcc (0 : ℝ) 1) := by
      unfold turnProfile
      fun_prop
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      hc.intervalIntegrable
    have hi' :
        (∫ r in (0 : ℝ)..1, turnProfile r) =
          (-1/2 + 3 - (5/2 : ℝ)) - 0 := by
      simpa [turnProfile] using hi
    norm_num at hi'
    exact hi'

lemma turnProfile_bounds :
    (∀ r ∈ Icc (0 : ℝ) 1, |turnProfile r| ≤ 2) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, |turnProfileDeriv r| ≤ 9) := by
  constructor
  · intro r hr
    dsimp [turnProfile]
    rw [abs_le]
    have hprod : 0 ≤ r * (1-r) := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
    constructor <;> nlinarith [sq_nonneg (r - 2/5), hprod]
  · intro r hr
    dsimp [turnProfileDeriv]
    rw [abs_le]
    constructor <;> nlinarith [hr.1, hr.2]

def turnPrimitive (r : ℝ) : ℝ := -1/2*r + 3*r^2 - (5/2 : ℝ)*r^3
def turnDuration (β a : ℝ) : ℝ := 9 * β * a^((-3 : ℝ)/2)
def turnY (β a s : ℝ) : ℝ :=
  β * a^((-1 : ℝ)/2) +
    β * a^((-3 : ℝ)/2) * turnDuration β a * turnPrimitive (s / turnDuration β a)
def turnH (β a s : ℝ) : ℝ :=
  β * a^((-3 : ℝ)/2) * turnProfile (s / turnDuration β a)
def turnV (β a s : ℝ) : ℝ := turnProfileDeriv (s / turnDuration β a) / 9

lemma turnPrimitive_deriv (r : ℝ) :
    HasDerivAt turnPrimitive (turnProfile r) r := by
  have h := ((hasDerivAt_const r (-1/2 : ℝ)).mul (hasDerivAt_id r)).add
    (((hasDerivAt_const r (3 : ℝ)).mul ((hasDerivAt_id r).pow 2)).sub
      ((hasDerivAt_const r (5/2 : ℝ)).mul ((hasDerivAt_id r).pow 3)))
  convert h using 1
  · funext s
    simp [turnPrimitive, turnProfile, Function.id_def]
    ring
  · simp [turnProfile, Function.id_def]
    ring

lemma turnPrimitive_values : turnPrimitive 0 = 0 ∧ turnPrimitive 1 = 0 := by
  constructor <;> norm_num [turnPrimitive]

lemma turnDuration_pos {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    0 < turnDuration β a := by
  unfold turnDuration
  positivity

lemma turnY_endpoint_values {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    turnY β a 0 = β * a^((-1 : ℝ)/2) ∧
      turnY β a (turnDuration β a) = β * a^((-1 : ℝ)/2) := by
  have hd := turnDuration_pos hβ ha
  have hne : turnDuration β a ≠ 0 := ne_of_gt hd
  have hp := turnPrimitive_values
  constructor
  · simp [turnY, hp.1]
  · rw [turnY]
    have hratio : turnDuration β a / turnDuration β a = (1 : ℝ) := div_self hne
    rw [hratio, hp.2]
    ring

lemma turnH_endpoint_values {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    turnH β a 0 = β * a^((-3 : ℝ)/2) * (-1/2) ∧
      turnH β a (turnDuration β a) = β * a^((-3 : ℝ)/2) * (-2) := by
  have hd := turnDuration_pos hβ ha
  have hne : turnDuration β a ≠ 0 := ne_of_gt hd
  have hp := turnProfile_values
  constructor
  · simp [turnH, hp.1]
  · rw [turnH]
    have hratio : turnDuration β a / turnDuration β a = (1 : ℝ) := div_self hne
    rw [hratio, hp.2.1]

lemma turnY_deriv {β a s : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hs : 0 < s) (hsd : s < turnDuration β a) :
    HasDerivAt (fun r => turnY β a r) (turnH β a s) s := by
  have hd := turnDuration_pos hβ ha
  have hne : turnDuration β a ≠ 0 := ne_of_gt hd
  have harg : HasDerivAt (fun r : ℝ => r / turnDuration β a)
      (1 / turnDuration β a) s := (hasDerivAt_id s).div_const _
  have hp := (turnPrimitive_deriv (s / turnDuration β a)).comp s harg
  have hmul := (hp.const_mul (β * a^((-3 : ℝ)/2) * turnDuration β a))
  have htot := hmul.add (hasDerivAt_const s (β * a^((-1 : ℝ)/2)))
  convert htot using 1
  · funext r
    simp [turnY, Function.comp_def]
    ring
  · simp [turnH]
    field_simp [hne]

lemma turnH_deriv {β a s : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (hs : 0 < s) (hsd : s < turnDuration β a) :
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

lemma turnV_bound {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) :
    ∀ s ∈ Set.Icc 0 (turnDuration β a), |turnV β a s| ≤ 1 := by
  intro s hs
  have hr0 : 0 ≤ s / turnDuration β a :=
    div_nonneg hs.1 (le_of_lt (turnDuration_pos hβ ha))
  have hr1 : s / turnDuration β a ≤ 1 := by
    exact (div_le_iff₀ (turnDuration_pos hβ ha)).2 (by simpa using hs.2)
  have hp := (turnProfile_bounds.2 (s / turnDuration β a) ⟨hr0, hr1⟩)
  dsimp [turnV]
  rw [abs_div]
  norm_num at hp ⊢
  nlinarith

def cutoffY (β b L x : ℝ) : ℝ := if x ≤ b then 0 else pY β b L x
def cutoffH (β b L x : ℝ) : ℝ := if x ≤ b then 0 else pH β b L x
def cutoffV (β b L x : ℝ) : ℝ := if x ≤ b then 0 else pV β b L x

lemma cutoffY_at_cutoff {β b L : ℝ} (hb : 0 < b) : cutoffY β b L b = 0 := by
  simp [cutoffY, pY_at_cutoff hb]

lemma cutoffH_at_cutoff {β b L : ℝ} (hb : 0 < b) (hL : L ≠ 0) :
    cutoffH β b L b = 0 := by
  simp [cutoffH, pH_at_cutoff hb hL]

lemma cutoffY_outer_value {β b L a : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hL : L ≠ 0) (hlog : Real.log (a / b) = L) :
    cutoffY β b L a = β * a^((-1 : ℝ)/2) := by
  by_cases h : a ≤ b
  · have hab : a = b := le_antisymm h ha
    subst a
    have hzero : L = 0 := by simpa using hlog.symm
    exact (hL hzero).elim
  · rw [cutoffY, if_neg h]
    exact pY_at_outer (lt_of_lt_of_le hb ha) hL hlog

lemma cutoffH_outer_value {β b L a : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hL : L ≠ 0) (hlog : Real.log (a / b) = L) :
    cutoffH β b L a = -β * a^((-3 : ℝ)/2) / 2 := by
  by_cases h : a ≤ b
  · have hab : a = b := le_antisymm h ha
    subst a
    have hzero : L = 0 := by simpa using hlog.symm
    exact (hL hzero).elim
  · rw [cutoffH, if_neg h]
    exact pH_at_outer (lt_of_lt_of_le hb ha) hL hlog

lemma pY_deriv {β b L x : ℝ} (hb : 0 < b) (hL : L ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun r => pY β b L r) (pH β b L x) x := by
  unfold pY pH
  have hxb : x / b ≠ 0 := ne_of_gt (div_pos hx hb)
  have hlog : HasDerivAt (fun r : ℝ => Real.log (r / b)) (1/x) x := by
    convert ((hasDerivAt_id x).div_const b).log hxb using 1
    · funext r; simp [Function.comp_def]
    · simp [Function.id_def]
      field_simp [hb.ne']
  have hs : HasDerivAt (fun r => Real.log (r / b) / L) (1/x/L) x :=
    hlog.div_const L
  have hp : HasDerivAt (fun r : ℝ => r ^ ((-1 : ℝ)/2))
      ((-1/2 : ℝ) * x ^ (((-1 : ℝ)/2) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hg0 : HasDerivAt pg (pg1 (Real.log (x/b)/L)) (Real.log (x/b)/L) := by
    have h2 := ((hasDerivAt_id (Real.log (x/b)/L)).pow 2).const_mul (3 : ℝ)
    have h3 := ((hasDerivAt_id (Real.log (x/b)/L)).pow 3).const_mul (2 : ℝ)
    convert h2.sub h3 using 1
    · funext y; simp [pg, pg1]
    · simp [pg1, Function.id_def]; ring
  have hg := hg0.comp x hs
  have hmul := hp.mul hg
  have htot := hmul.const_mul β
  convert htot using 1
  · funext r
    simp [Function.comp_def, Pi.mul_apply]
    ring
  · simp [pH, pg1, Function.id_def]
    have hxpow : x ^ ((-1 : ℝ)/2) = x ^ ((-3 : ℝ)/2) * x := by
      calc
        x ^ ((-1 : ℝ)/2) = x ^ (((-3 : ℝ)/2) + 1) := by congr 1 <;> norm_num
        _ = x ^ ((-3 : ℝ)/2) * x ^ (1 : ℝ) := by rw [Real.rpow_add hx]
        _ = x ^ ((-3 : ℝ)/2) * x := by rw [Real.rpow_one]
    rw [hxpow]
    field_simp [hL, hx.ne']
    ring

lemma pH_deriv {β b L x : ℝ} (hb : 0 < b) (hL : L ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun r => pH β b L r) (pV β b L x) x := by
  unfold pH pV
  have hxb : x / b ≠ 0 := ne_of_gt (div_pos hx hb)
  have hlog : HasDerivAt (fun r : ℝ => Real.log (r / b)) (1/x) x := by
    convert ((hasDerivAt_id x).div_const b).log hxb using 1
    · funext r; simp [Function.comp_def]
    · simp [Function.id_def]
      field_simp [hb.ne']
  have hs : HasDerivAt (fun r => Real.log (r / b) / L) (1/x/L) x :=
    hlog.div_const L
  have hp : HasDerivAt (fun r : ℝ => r ^ ((-3 : ℝ)/2))
      (((-3 : ℝ)/2) * x ^ (((-3 : ℝ)/2) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hg0 : HasDerivAt pg (pg1 (Real.log (x/b)/L)) (Real.log (x/b)/L) := by
    have h2 := ((hasDerivAt_id (Real.log (x/b)/L)).pow 2).const_mul (3 : ℝ)
    have h3 := ((hasDerivAt_id (Real.log (x/b)/L)).pow 3).const_mul (2 : ℝ)
    convert h2.sub h3 using 1
    · funext y; simp [pg, pg1]
    · simp [pg1, Function.id_def]; ring
  have hg1 : HasDerivAt pg1 (pg2 (Real.log (x/b)/L)) (Real.log (x/b)/L) := by
    have h1 := (hasDerivAt_id (Real.log (x/b)/L)).const_mul (6 : ℝ)
    have h2 := ((hasDerivAt_id (Real.log (x/b)/L)).pow 2).const_mul (6 : ℝ)
    convert h1.sub h2 using 1
    · funext y; simp [pg1, pg2]
    · simp [pg2, Function.id_def]; ring
  have hg := hg0.comp x hs
  have hg1c := hg1.comp x hs
  have hB : HasDerivAt
      (fun r => -pg (Real.log (r/b)/L)/2 + pg1 (Real.log (r/b)/L)/L)
      ((-pg1 (Real.log (x/b)/L)/2) * (1/x/L) +
        pg2 (Real.log (x/b)/L) * (1/x/L) / L) x := by
    convert (hg.neg.div_const (2 : ℝ)).add (hg1c.div_const L) using 1
    · funext r
      simp [Function.comp_def, pg, pg1]
    · simp [Function.comp_def, Function.id_def]
      ring
  have hmul := hp.mul hB
  have htot := hmul.const_mul β
  convert htot using 1
  · funext r
    simp [Function.comp_def, Pi.mul_apply]
    ring
  · simp [pV, pg1, pg2, Function.id_def]
    have hxpow : x ^ ((-1 : ℝ)/2) = x ^ ((-3 : ℝ)/2) * x := by
      calc
        x ^ ((-1 : ℝ)/2) = x ^ (((-3 : ℝ)/2) + 1) := by congr 1 <;> norm_num
        _ = x ^ ((-3 : ℝ)/2) * x ^ (1 : ℝ) := by rw [Real.rpow_add hx]
        _ = x ^ ((-3 : ℝ)/2) * x := by rw [Real.rpow_one]
    have hxpow2 : x ^ ((-3 : ℝ)/2) = x ^ ((-5 : ℝ)/2) * x := by
      calc
        x ^ ((-3 : ℝ)/2) = x ^ (((-5 : ℝ)/2) + 1) := by congr 1 <;> norm_num
        _ = x ^ ((-5 : ℝ)/2) * x ^ (1 : ℝ) := by rw [Real.rpow_add hx]
        _ = x ^ ((-5 : ℝ)/2) * x := by rw [Real.rpow_one]
    rw [show ((-3 : ℝ)/2) - 1 = (-5 : ℝ)/2 by norm_num]
    rw [hxpow2]
    field_simp [hL, hx.ne']
    ring

lemma cutoffY_deriv_ae {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) :
    ∀ᵐ t ∂volume, t ∈ Ioc 0 a →
      HasDerivAt (fun r => cutoffY β b L r) (cutoffH β b L t) t := by
  have hne : ∀ᵐ t ∂volume, t ≠ b := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with t htb
  intro ht
  by_cases hle : t ≤ b
  · have hlt : t < b := lt_of_le_of_ne hle htb
    have heq : (fun r => cutoffY β b L r) =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      have hr' : r < b := hr
      simp [cutoffY, le_of_lt hr']
    have hh : cutoffH β b L t = 0 := by simp [cutoffH, hle]
    rw [hh]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq heq
  · have hgt : b < t := lt_of_not_ge hle
    have heq : (fun r => cutoffY β b L r) =ᶠ[nhds t] (fun r => pY β b L r) := by
      filter_upwards [Ioi_mem_nhds hgt] with r hr
      have hr' : b < r := hr
      simp [cutoffY, not_le.mpr hr']
    have hh : cutoffH β b L t = pH β b L t := by simp [cutoffH, hle]
    rw [hh]
    exact (pY_deriv hb hL (lt_trans hb hgt)).congr_of_eventuallyEq heq

lemma cutoffH_deriv_ae {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) :
    ∀ᵐ t ∂volume, t ∈ Ioc 0 a →
      HasDerivAt (fun r => cutoffH β b L r) (cutoffV β b L t) t := by
  have hne : ∀ᵐ t ∂volume, t ≠ b := by
    simp [ae_iff, measure_singleton]
  filter_upwards [hne] with t htb
  intro ht
  by_cases hle : t ≤ b
  · have hlt : t < b := lt_of_le_of_ne hle htb
    have heq : (fun r => cutoffH β b L r) =ᶠ[nhds t] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with r hr
      have hr' : r < b := hr
      simp [cutoffH, le_of_lt hr']
    have hv : cutoffV β b L t = 0 := by simp [cutoffV, hle]
    rw [hv]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq heq
  · have hgt : b < t := lt_of_not_ge hle
    have heq : (fun r => cutoffH β b L r) =ᶠ[nhds t] (fun r => pH β b L r) := by
      filter_upwards [Ioi_mem_nhds hgt] with r hr
      have hr' : b < r := hr
      simp [cutoffH, not_le.mpr hr']
    have hv : cutoffV β b L t = pV β b L t := by simp [cutoffV, hle]
    rw [hv]
    exact (pH_deriv hb hL (lt_trans hb hgt)).congr_of_eventuallyEq heq

lemma pY_lipschitzOnWith {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) : ∃ K : NNReal, LipschitzOnWith K (pY β b L) (Icc b a) := by
  have hc := isCompact_Icc.exists_bound_of_continuousOn
    (pH_continuousOn (β := β) hb hL ha)
  rcases hc with ⟨C, hC⟩
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc b a)
  · intro x hx
    exact (pY_deriv (β := β) hb hL (lt_of_lt_of_le hb hx.1)).differentiableAt
  · intro x hx
    have hd := (pY_deriv (β := β) hb hL (lt_of_lt_of_le hb hx.1)).deriv
    rw [hd]
    change ‖pH β b L x‖₊ ≤ K
    have hreal := hC x hx
    change ‖pH β b L x‖ ≤ max C 0
    exact le_trans hreal (le_max_left _ _)
  · exact convex_Icc b a

lemma pH_lipschitzOnWith {β b L a : ℝ} (hb : 0 < b) (hL : L ≠ 0)
    (ha : b ≤ a) : ∃ K : NNReal, LipschitzOnWith K (pH β b L) (Icc b a) := by
  have hc := isCompact_Icc.exists_bound_of_continuousOn
    (pV_continuousOn (β := β) hb hL ha)
  rcases hc with ⟨C, hC⟩
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨K, ?_⟩
  apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (s := Icc b a)
  · intro x hx
    exact (pH_deriv (β := β) hb hL (lt_of_lt_of_le hb hx.1)).differentiableAt
  · intro x hx
    have hd := (pH_deriv (β := β) hb hL (lt_of_lt_of_le hb hx.1)).deriv
    rw [hd]
    change ‖pV β b L x‖₊ ≤ K
    have hreal := hC x hx
    change ‖pV β b L x‖ ≤ max C 0
    exact le_trans hreal (le_max_left _ _)
  · exact convex_Icc b a

lemma cutoffY_absolutelyContinuousOnInterval {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) :
    AbsolutelyContinuousOnInterval (cutoffY β b L) 0 a := by
  rcases pY_lipschitzOnWith (β := β) hb hL ha with ⟨K, hK⟩
  have hz : LipschitzOnWith K (fun _ : ℝ => (0 : ℝ)) (Icc 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa using (mul_nonneg (show 0 ≤ (K : ℝ) from NNReal.coe_nonneg K)
      (dist_nonneg : 0 ≤ dist (x : ℝ) y))
  apply piecewise_absolutelyContinuousOnInterval (a := 0) (c := b)
    (b := a) (K := K)
  · exact le_of_lt hb
  · exact ha
  · exact hz
  · exact hK
  · exact (pY_at_cutoff (β := β) (L := L) hb).symm

lemma cutoffH_absolutelyContinuousOnInterval {β b L a : ℝ}
    (hb : 0 < b) (hL : L ≠ 0) (ha : b ≤ a) :
    AbsolutelyContinuousOnInterval (cutoffH β b L) 0 a := by
  rcases pH_lipschitzOnWith (β := β) hb hL ha with ⟨K, hK⟩
  have hz : LipschitzOnWith K (fun _ : ℝ => (0 : ℝ)) (Icc 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa using (mul_nonneg (show 0 ≤ (K : ℝ) from NNReal.coe_nonneg K)
      (dist_nonneg : 0 ≤ dist (x : ℝ) y))
  apply piecewise_absolutelyContinuousOnInterval (a := 0) (c := b)
    (b := a) (K := K)
  · exact le_of_lt hb
  · exact ha
  · exact hz
  · exact hK
  · exact (pH_at_cutoff (β := β) (L := L) hb hL).symm

def returnX (a r : ℝ) : ℝ := a - r
def returnY (β a r : ℝ) : ℝ := β * a^((-5 : ℝ)/2) * (a-r)^2
def returnH (β a r : ℝ) : ℝ := -2 * β * a^((-5 : ℝ)/2) * (a-r)
def returnV (β a _r : ℝ) : ℝ := 2 * β * a^((-5 : ℝ)/2)

lemma returnY_deriv {β a r : ℝ} (ha : 0 < a) :
    HasDerivAt (returnY β a) (returnH β a r) r := by
  unfold returnY returnH
  have h := ((hasDerivAt_const r a).sub (hasDerivAt_id r)).pow 2
  have h' := h.const_mul (β * a^((-5 : ℝ)/2))
  convert h' using 1 <;> simp [Function.id_def]
  ring

lemma returnH_deriv {β a r : ℝ} (ha : 0 < a) :
    HasDerivAt (returnH β a) (returnV β a r) r := by
  unfold returnH returnV
  have h := ((hasDerivAt_const r a).sub (hasDerivAt_id r)).const_mul
    (-2 * β * a^((-5 : ℝ)/2))
  convert h using 1 <;> simp [Function.id_def]

lemma return_qMinus_zero {β a r : ℝ} (ha : 0 < a) (hr0 : 0 ≤ r) (hra : r ≤ a) :
    2 * returnX a r * returnH β a r + 4 * returnY β a r = 0 := by
  unfold returnX returnH returnY
  ring

lemma return_negative_integrand {β a r : ℝ} (ha : 0 < a) (hr0 : 0 ≤ r) (hra : r ≤ a) :
    (2 * returnX a r * returnH β a r + 4 * returnY β a r)^2 -
      returnX a r^2 * returnY β a r^2 =
      -β^2 * a^(-5 : ℝ) * (a-r)^6 := by
  unfold returnX returnH returnY
  have hpow : a^((-5 : ℝ)/2) * a^((-5 : ℝ)/2) = a^(-5 : ℝ) := by
    rw [← Real.rpow_add ha]
    norm_num
  calc
    (2 * (a-r) * (-2 * β * a^((-5 : ℝ)/2) * (a-r)) +
        4 * (β * a^((-5 : ℝ)/2) * (a-r)^2))^2 -
        (a-r)^2 * (β * a^((-5 : ℝ)/2) * (a-r)^2)^2 =
        -β^2 * (a^((-5 : ℝ)/2) * a^((-5 : ℝ)/2)) * (a-r)^6 := by ring
    _ = -β^2 * a^(-5 : ℝ) * (a-r)^6 := by rw [hpow]

lemma return_endpoint_values {β a : ℝ} (ha : 0 < a) :
    returnX a 0 = a ∧ returnY β a 0 = β * a^((-1 : ℝ)/2) ∧
      returnH β a 0 = -2 * β * a^((-3 : ℝ)/2) ∧
      returnX a a = 0 ∧ returnY β a a = 0 ∧ returnH β a a = 0 := by
  have hpow : a^((-5 : ℝ)/2) * a^2 = a^((-1 : ℝ)/2) := by
    calc
      a^((-5 : ℝ)/2) * a^2 = a^((-5 : ℝ)/2) * a^(2 : ℝ) := by
        norm_num [Real.rpow_natCast]
      _ = a^(((-5 : ℝ)/2) + 2) := by rw [← Real.rpow_add ha]
      _ = a^((-1 : ℝ)/2) := by congr 1 <;> norm_num
  have hpow' : a^((-5 : ℝ)/2) * a = a^((-3 : ℝ)/2) := by
    calc
      a^((-5 : ℝ)/2) * a = a^((-5 : ℝ)/2) * a^(1 : ℝ) := by
        rw [Real.rpow_one]
      _ = a^(((-5 : ℝ)/2) + 1) := by rw [← Real.rpow_add ha]
      _ = a^((-3 : ℝ)/2) := by congr 1 <;> norm_num
  have hy : β * a^((-5 : ℝ)/2) * a^2 = β * a^((-1 : ℝ)/2) := by
    rw [show β * a^((-5 : ℝ)/2) * a^2 =
        β * (a^((-5 : ℝ)/2) * a^2) by ring, hpow]
  have hh : -2 * β * a^((-5 : ℝ)/2) * a =
      -2 * β * a^((-3 : ℝ)/2) := by
    rw [show -2 * β * a^((-5 : ℝ)/2) * a =
        -2 * β * (a^((-5 : ℝ)/2) * a) by ring, hpow']
  have hhpos : 2 * β * a^((-5 : ℝ)/2) * a =
      2 * β * a^((-3 : ℝ)/2) := by
    rw [show 2 * β * a^((-5 : ℝ)/2) * a =
        2 * β * (a^((-5 : ℝ)/2) * a) by ring, hpow']
  simp [returnX, returnY, returnH, hy, hh, hhpos]

lemma returnV_bound {β a : ℝ} (ha : 0 < a)
    (hβ : 0 ≤ β) (hβa : 2 * β * a^((-5 : ℝ)/2) ≤ 1) :
    ∀ r ∈ Icc (0 : ℝ) a, |returnV β a r| ≤ 1 := by
  intro r hr
  unfold returnV
  rw [abs_of_nonneg]
  · exact hβa
  · positivity

end
end FourDimensionalSTLC
