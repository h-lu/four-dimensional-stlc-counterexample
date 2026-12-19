import FourDimensionalSTLC.Semantics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace FourDimensionalSTLC
open MeasureTheory Set Filter Topology
noncomputable section

def deltaCutoff (a : ℝ) : ℝ := a * Real.exp (-1 / (4*a))
def logPlusCutoff (r : ℝ) : ℝ := max (Real.log r) 0
def wCutoff (a x : ℝ) : ℝ := -1 / (2 + logPlusCutoff (|x| / deltaCutoff a))

lemma deltaCutoff_pos {a : ℝ} (ha : 0 < a) : 0 < deltaCutoff a := by
  dsimp [deltaCutoff]
  positivity

lemma deltaCutoff_le {a : ℝ} (ha : 0 < a) : deltaCutoff a ≤ a := by
  dsimp [deltaCutoff]
  have he : Real.exp (-1 / (4*a)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hden : 0 < 4*a := by positivity
    have hpos : 0 ≤ (1:ℝ) / (4*a) := le_of_lt (one_div_pos.mpr hden)
    have : -1 / (4*a) = -((1:ℝ) / (4*a)) := by ring
    rw [this]
    exact neg_nonpos.mpr hpos
  nlinarith [mul_le_mul_of_nonneg_left he (le_of_lt ha)]

lemma wCutoff_bounds {a x : ℝ} (ha : 0 < a) :
    -1/2 ≤ wCutoff a x ∧ wCutoff a x ≤ 0 := by
  have hd : 0 < deltaCutoff a := deltaCutoff_pos ha
  have hlog : 0 ≤ logPlusCutoff (|x| / deltaCutoff a) := le_max_right _ _
  have hden : 0 < 2 + logPlusCutoff (|x| / deltaCutoff a) := by linarith
  dsimp [wCutoff]
  constructor
  · apply (le_div_iff₀ hden).2
    linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hden)

lemma wCutoff_abs_lower {a x : ℝ} (ha : 0 < a) (ha8 : a ≤ 1/8) (hx : |x| ≤ a) :
    2*a ≤ |wCutoff a x| := by
  have hd : 0 < deltaCutoff a := deltaCutoff_pos ha
  have hratio : |x| / deltaCutoff a ≤ Real.exp (1/(4*a)) := by
    rw [div_le_iff₀ hd]
    dsimp [deltaCutoff]
    calc
      |x| ≤ a := hx
      _ ≤ a * (Real.exp (1/(4*a)) * Real.exp (-(1/(4*a)))) := by
        have he : Real.exp (1/(4*a)) * Real.exp (-(1/(4*a))) = 1 := by
          rw [← Real.exp_add]
          simp
        rw [he, mul_one]
      _ = _ := by ring
  have hlog : logPlusCutoff (|x| / deltaCutoff a) ≤ 1/(4*a) := by
    dsimp [logPlusCutoff]
    apply max_le
    · by_cases hzero : |x| / deltaCutoff a = 0
      · have hden4 : 0 < 4*a := by positivity
        have : 0 ≤ (1:ℝ) / (4*a) := le_of_lt (one_div_pos.mpr hden4)
        simpa [hzero] using this
      · have hxne : x ≠ 0 := by
          intro hx0
          apply hzero
          simp [hx0]
        have hp : 0 < |x| / deltaCutoff a := div_pos (abs_pos.mpr hxne) hd
        have hpe : 0 < Real.exp (1/(4*a)) := Real.exp_pos _
        rw [← Real.log_exp (1/(4*a))]
        exact Real.strictMonoOn_log.monotoneOn hp hpe hratio
    · have hden4 : 0 < 4*a := by positivity
      have : 0 ≤ (1:ℝ) / (4*a) := le_of_lt (one_div_pos.mpr hden4)
      exact this
  have hlog0 : 0 ≤ logPlusCutoff (|x| / deltaCutoff a) := le_max_right _ _
  have hden : 0 < 2 + logPlusCutoff (|x| / deltaCutoff a) := by linarith
  have habs : |wCutoff a x| = 1 / (2 + logPlusCutoff (|x| / deltaCutoff a)) := by
    simp [wCutoff, abs_div, abs_of_pos hden]
  rw [habs]
  apply (le_div_iff₀ hden).2
  have ha4 : 0 < 4*a := by positivity
  have hmul : (4*a) * (1/(4*a)) = 1 := by field_simp
  nlinarith [hlog, hmul]


lemma wCutoff_deriv_mul_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x)
    (houter : deltaCutoff a < x) :
    x * deriv (wCutoff a) x = (wCutoff a x)^2 := by
  have hd : 0 < deltaCutoff a := deltaCutoff_pos ha
  have harg : 1 < x / deltaCutoff a := by
    apply (lt_div_iff₀ hd).2
    linarith
  have hlogpos : 0 < Real.log (x / deltaCutoff a) := by
    exact Real.log_pos harg
  have hcontarg : ContinuousAt (fun y : ℝ => |y| / deltaCutoff a) x := by
    exact (continuousAt_id.abs).div_const _
  have evpos : ∀ᶠ y : ℝ in 𝓝 x, 0 < y := eventually_gt_nhds hx
  have evarg : ∀ᶠ y : ℝ in 𝓝 x, 1 < |y| / deltaCutoff a := by
    have harg' : 1 < |x| / deltaCutoff a := by simpa [abs_of_pos hx] using harg
    exact hcontarg.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show |x| / deltaCutoff a ∈ Ioi 1 from harg'))
  have evsmooth :
      (wCutoff a) =ᶠ[𝓝 x] (fun y : ℝ => -1 / (2 + Real.log (y / deltaCutoff a))) := by
    filter_upwards [evpos, evarg] with y hy hya
    have hlya : 0 < Real.log (|y| / deltaCutoff a) := by
      exact Real.log_pos hya
    have hlya' : 0 < Real.log (y / deltaCutoff a) := by simpa [abs_of_pos hy] using hlya
    simp only [wCutoff, logPlusCutoff, abs_of_pos hy]
    rw [max_eq_left hlya'.le]
  have hdiv := (hasDerivAt_id x).div_const (deltaCutoff a)
  have hlog := hdiv.log (by simp [hd.ne', hx.ne'])
  have hden := hlog.add_const 2
  have hinv := hden.inv (by
    have : 0 < Real.log (x / deltaCutoff a) + 2 := by
      simpa using add_pos_of_pos_of_nonneg hlogpos (by norm_num)
    simpa [add_comm] using this.ne')
  have hsmooth := hinv.neg
  have hsmooth' : HasDerivAt (fun y : ℝ => -1 / (2 + Real.log (y / deltaCutoff a)))
      (1 / x / (2 + Real.log (x / deltaCutoff a))^2) x := by
    convert hsmooth using 1
    · funext y
      simp [Function.comp_def, div_eq_mul_inv, add_comm]
    · simp only [id_eq]
      field_simp [hd.ne', hx.ne']
      ring
  have hw : HasDerivAt (wCutoff a)
      (1 / x / (2 + Real.log (x / deltaCutoff a))^2) x :=
    hsmooth'.congr_of_eventuallyEq evsmooth
  rw [hw.deriv]
  have hden : 2 + Real.log (x / deltaCutoff a) ≠ 0 := by linarith
  dsimp [wCutoff, logPlusCutoff]
  rw [abs_of_pos hx, max_eq_left hlogpos.le]
  field_simp [hd.ne', hx.ne', hden]


lemma wCutoff_even (a x : ℝ) : wCutoff a (-x) = wCutoff a x := by
  simp [wCutoff]

lemma wCutoff_deriv_mul_neg {a x : ℝ} (ha : 0 < a) (hx : x < 0)
    (houter : deltaCutoff a < |x|) :
    x * deriv (wCutoff a) x = (wCutoff a x)^2 := by
  let r : ℝ := -x
  have hr : 0 < r := by dsimp [r]; linarith
  have houterr : deltaCutoff a < r := by simpa [r, abs_of_neg hx] using houter
  have hp := wCutoff_deriv_mul_pos ha hr houterr
  have heven : (fun t : ℝ => wCutoff a (-t)) = wCutoff a := by
    funext t
    simpa using wCutoff_even a t
  have hd := congrArg (fun f : ℝ → ℝ => deriv f r) heven
  rw [deriv_comp_neg] at hd
  have hd' : -deriv (wCutoff a) x = deriv (wCutoff a) r := by
    simpa [r] using hd
  have hdr : deriv (wCutoff a) x = - deriv (wCutoff a) r := by linarith
  rw [hdr]
  have hwval : wCutoff a r = wCutoff a x := by
    symm
    simpa [r] using wCutoff_even a r
  rw [← hwval]
  dsimp [r] at hp ⊢
  nlinarith [hp]


lemma wCutoff_deriv_mul_outer {a x : ℝ} (ha : 0 < a) (hx : x ≠ 0)
    (houter : deltaCutoff a < |x|) :
    x * deriv (wCutoff a) x = (wCutoff a x)^2 := by
  by_cases hxp : 0 < x
  · exact wCutoff_deriv_mul_pos ha hxp (by simpa [abs_of_pos hxp] using houter)
  · have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hxp) hx
    exact wCutoff_deriv_mul_neg ha hxn houter

lemma wCutoff_deriv_inner {a x : ℝ} (ha : 0 < a)
    (hinner : |x| < deltaCutoff a) :
    deriv (wCutoff a) x = 0 := by
  have hd : 0 < deltaCutoff a := deltaCutoff_pos ha
  have hcontarg : ContinuousAt (fun y : ℝ => |y| / deltaCutoff a) x := by
    exact (continuousAt_id.abs).div_const _
  have evarg : ∀ᶠ y : ℝ in 𝓝 x, |y| / deltaCutoff a < 1 := by
    change (fun y : ℝ => |y| / deltaCutoff a) ⁻¹' Iio 1 ∈ 𝓝 x
    apply hcontarg.preimage_mem_nhds
    apply isOpen_Iio.mem_nhds
    change |x| / deltaCutoff a < 1
    rw [div_lt_iff₀ hd]
    nlinarith
  have evconst :
      (wCutoff a) =ᶠ[𝓝 x] (fun _ : ℝ => (-1/2 : ℝ)) := by
    filter_upwards [evarg] with y hya
    have hnon : 0 ≤ |y| / deltaCutoff a := by positivity
    have hlog : Real.log (|y| / deltaCutoff a) ≤ 0 := Real.log_nonpos hnon (le_of_lt hya)
    simp [wCutoff, logPlusCutoff, max_eq_right hlog]
  exact ((hasDerivAt_const x (-1/2)).congr_of_eventuallyEq evconst).deriv


/-- The outer-region algebra for the `u=1` square in the rough barrier. -/
lemma rough_plus_outer_lower (p : State) (w D : ℝ) (hD : D = w^2) :
    qPlus p ^ 2 + w * y p * qPlus p + D * (y p)^2 ≥
      w^2 * (y p)^2 / 2 := by
  nlinarith [sq_nonneg (qPlus p + w * y p)]

/-- The cutoff-region algebra for the `u=1` square. -/
lemma rough_plus_inner_lower (p : State) :
    qPlus p ^ 2 - (1/2 : ℝ) * y p * qPlus p ≥
      (1/2 : ℝ)^2 * (y p)^2 / 2 - 2 * (x p)^2 * (h p)^2 := by
  rw [qPlus]
  nlinarith [sq_nonneg (2 * x p * h p + (y p) / 2)]

/-- The `u=-1` endpoint algebra used by the rough barrier. -/
lemma rough_minus_lower (p : State) (w D : ℝ)
    (hw0 : -1/2 ≤ w) (hw1 : w ≤ 0) (hD0 : 0 ≤ D) (hD : D ≤ w^2) :
    qMinus p ^ 2 + w * y p * qMinus p - (5*w+D)*(y p)^2 ≥
      w^2 * (y p)^2 / 2 := by
  have hwprod : 0 ≤ (-w) * (w + 1/2) :=
    mul_nonneg (by linarith) (by linarith)
  have hwsq : w^2 ≤ -w/2 := by nlinarith [hwprod]
  have hpoly : -5*w - D - 3*w^2/4 ≥ 0 := by
    nlinarith [hD, hwsq]
  nlinarith [sq_nonneg (qMinus p + w * y p / 2)]


/-- The part before the standalone `-x^2 y^2` term is affine in `u`. -/
def barrierExpr (p : State) (u w D : ℝ) : ℝ :=
  squareCost u p + u * (w + D) * (y p)^2 + 2 * x p * w * y p * h p

lemma barrierExpr_one (p : State) (w D : ℝ) :
    barrierExpr p 1 w D = qPlus p ^ 2 + w * y p * qPlus p + D * (y p)^2 := by
  simp [barrierExpr, squareCost, qPlus, qMinus]
  ring

lemma barrierExpr_neg_one (p : State) (w D : ℝ) :
    barrierExpr p (-1) w D = qMinus p ^ 2 + w * y p * qMinus p - (5*w+D)*(y p)^2 := by
  simp [barrierExpr, squareCost, qPlus, qMinus]
  ring

lemma barrierExpr_interp (p : State) (u w D : ℝ) :
    barrierExpr p u w D =
      ((1+u)/2) * barrierExpr p 1 w D + ((1-u)/2) * barrierExpr p (-1) w D := by
  simp [barrierExpr, squareCost]
  ring

lemma barrierExpr_lower_of_endpoints (p : State) (u w D L : ℝ)
    (hu : |u| ≤ 1)
    (hplus : L ≤ barrierExpr p 1 w D)
    (hminus : L ≤ barrierExpr p (-1) w D) :
    L ≤ barrierExpr p u w D := by
  rw [barrierExpr_interp]
  have hu' := abs_le.mp hu
  have h₁ : 0 ≤ (1+u)/2 := by linarith [hu'.1]
  have h₂ : 0 ≤ (1-u)/2 := by linarith [hu'.2]
  have hsum : (1+u)/2 + (1-u)/2 = (1 : ℝ) := by ring
  nlinarith [mul_le_mul_of_nonneg_left hplus h₁,
    mul_le_mul_of_nonneg_left hminus h₂]


lemma rough_total_nonneg_of_barrier (p : State) (u w D : ℝ)
    (hu : |u| ≤ 1)
    (hx : (x p)^2 ≤ w^2 / 2)
    (hplus : w^2 * (y p)^2 / 2 ≤ barrierExpr p 1 w D)
    (hminus : w^2 * (y p)^2 / 2 ≤ barrierExpr p (-1) w D) :
    0 ≤ barrierExpr p u w D - (x p)^2 * (y p)^2 := by
  have hbar := barrierExpr_lower_of_endpoints p u w D
    (w^2 * (y p)^2 / 2) hu hplus hminus
  have hxy := mul_le_mul_of_nonneg_right hx (sq_nonneg (y p))
  nlinarith

end
end FourDimensionalSTLC


namespace FourDimensionalSTLC
open MeasureTheory Set Filter Topology Asymptotics
noncomputable section

lemma logPlusCutoff_lipschitzOn_Ici :
    LipschitzOnWith (1 : NNReal) logPlusCutoff (Set.Ici (0 : ℝ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  have ordered : ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r ≤ s →
      dist (logPlusCutoff r) (logPlusCutoff s) ≤ dist r s := by
    intro r s hr hs hrs
    have hrsabs : |r - s| = s - r := by rw [abs_of_nonpos (sub_nonpos.mpr hrs)] ; ring
    rw [Real.dist_eq, Real.dist_eq, hrsabs]
    by_cases hs1 : s ≤ 1
    · have hr1 : r ≤ 1 := le_trans hrs hs1
      have hrl : Real.log r ≤ 0 := Real.log_nonpos hr hr1
      have hsl : Real.log s ≤ 0 := Real.log_nonpos hs hs1
      simp [logPlusCutoff, max_eq_right hrl, max_eq_right hsl]
      exact hrs
    · have hs1' : 1 < s := lt_of_not_ge hs1
      by_cases hr1 : 1 ≤ r
      · have hposr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
        have hlog : Real.log s - Real.log r ≤ s - r := by
          have hratio : 0 < s / r := div_pos (lt_trans zero_lt_one hs1') hposr
          have hlogratio := Real.log_le_sub_one_of_pos hratio
          rw [Real.log_div (ne_of_gt (lt_trans zero_lt_one hs1')) hposr.ne'] at hlogratio
          have hmul : r * (s / r - 1) = s - r := by field_simp
          nlinarith [hlogratio, hmul]
        simp only [logPlusCutoff]
        rw [max_eq_left (Real.log_nonneg hr1)]
        rw [max_eq_left (Real.log_pos hs1').le]
        have hlogs : Real.log r ≤ Real.log s :=
          Real.strictMonoOn_log.monotoneOn (lt_of_lt_of_le zero_lt_one hr1)
            (lt_trans zero_lt_one hs1') hrs
        rw [abs_of_nonpos (sub_nonpos.mpr hlogs)]
        linarith [hlog]
      · have hr1' : r < 1 := lt_of_not_ge hr1
        have hrlog : Real.log r ≤ 0 := Real.log_nonpos hr hr1'.le
        have hslog : 0 ≤ Real.log s := (Real.log_pos hs1').le
        simp only [logPlusCutoff]
        rw [max_eq_right hrlog, max_eq_left hslog]
        have hlog : Real.log s ≤ s - 1 := by
          have hh := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hs1')
          nlinarith
        rw [abs_of_nonpos (by linarith [hslog])]
        linarith
  intro r hr s hs
  rcases le_total r s with hrs | hsr
  · simpa only [NNReal.coe_one, one_mul] using ordered r s hr hs hrs
  · rw [dist_comm (logPlusCutoff r) (logPlusCutoff s), dist_comm r s]
    convert ordered s r hs hr hsr using 1 <;> simp

lemma outerCutoff_lipschitzOn_Ici :
    LipschitzOnWith (1/4 : NNReal) (fun q : ℝ => -1 / (2 + q)) (Set.Ici (0 : ℝ)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro q hq r hr
  have hq0 : 0 ≤ q := hq
  have hr0 : 0 ≤ r := hr
  have hqden : 0 < 2 + q := by linarith
  have hrden : 0 < 2 + r := by linarith
  rw [Real.dist_eq, Real.dist_eq]
  have hdiff : -1 / (2 + q) - (-1 / (2 + r)) =
      (q - r) / ((2+q)*(2+r)) := by field_simp; ring
  rw [hdiff]
  have hden4 : 4 ≤ (2+q)*(2+r) := by nlinarith [mul_nonneg hq0 hr0]
  have habsden : |(q-r) / ((2+q)*(2+r))| = |q-r| / ((2+q)*(2+r)) := by
    rw [abs_div, abs_of_pos (mul_pos hqden hrden)]
  rw [habsden]
  calc
    |q-r| / ((2+q)*(2+r)) ≤ |q-r| / 4 := by gcongr
    _ = (1/4 : ℝ) * |q-r| := by ring

lemma wCutoff_lipschitzWith {a : ℝ} (ha : 0 < a) :
    LipschitzWith (⟨1 / deltaCutoff a, le_of_lt (one_div_pos.mpr (deltaCutoff_pos ha))⟩ : NNReal)
      (wCutoff a) := by
  have hd : 0 < deltaCutoff a := deltaCutoff_pos ha
  have hratio : LipschitzWith (⟨1 / deltaCutoff a, le_of_lt (one_div_pos.mpr hd)⟩ : NNReal)
      (fun x : ℝ => |x| / deltaCutoff a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have hab1 : |x| - |y| ≤ |x-y| := abs_sub_abs_le_abs_sub x y
    have hab2 : |y| - |x| ≤ |x-y| := by
      simpa [abs_sub_comm] using (abs_sub_abs_le_abs_sub y x)
    have hab : |(|x| - |y|)| ≤ |x-y| := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hrewrite : |x| / deltaCutoff a - |y| / deltaCutoff a =
        (|x| - |y|) / deltaCutoff a := by ring
    rw [hrewrite, abs_div, abs_of_pos hd]
    have hdiv := div_le_div_of_nonneg_right hab (le_of_lt hd)
    change |(|x| - |y|)| / deltaCutoff a ≤ (1 / deltaCutoff a) * |x-y|
    convert hdiv using 1 <;> ring
  have hcomp : LipschitzOnWith
      (⟨1 / deltaCutoff a, le_of_lt (one_div_pos.mpr hd)⟩ : NNReal)
      (fun x : ℝ => logPlusCutoff (|x| / deltaCutoff a)) (Set.univ : Set ℝ) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hlog := logPlusCutoff_lipschitzOn_Ici.dist_le_mul
      (|x| / deltaCutoff a) (by exact div_nonneg (abs_nonneg _) (le_of_lt hd))
      (|y| / deltaCutoff a) (by exact div_nonneg (abs_nonneg _) (le_of_lt hd))
    have hrat := hratio.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at hlog hrat ⊢
    have hlog' := by simpa only [NNReal.coe_one, one_mul] using hlog
    exact le_trans hlog' hrat
  have hout : LipschitzOnWith
      ((1/4 : NNReal) * ⟨1 / deltaCutoff a, le_of_lt (one_div_pos.mpr hd)⟩)
      (fun x : ℝ => -1 / (2 + logPlusCutoff (|x| / deltaCutoff a))) (Set.univ : Set ℝ) := by
    simpa only [Function.comp_def] using
      (outerCutoff_lipschitzOn_Ici.comp hcomp
        (by intro x hx; change 0 ≤ logPlusCutoff (|x| / deltaCutoff a); exact le_max_right _ _))
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := hout.dist_le_mul x (by simp) y (by simp)
  rw [Real.dist_eq, Real.dist_eq] at hh ⊢
  have hconst : ((1/4 : NNReal) *
      (⟨1 / deltaCutoff a, le_of_lt (one_div_pos.mpr hd)⟩ : NNReal) : ℝ) ≤
      (⟨1 / deltaCutoff a, le_of_lt (one_div_pos.mpr hd)⟩ : NNReal) := by
    dsimp
    have hKpos : 0 ≤ (1 / deltaCutoff a) := le_of_lt (one_div_pos.mpr hd)
    nlinarith
  exact le_trans hh (mul_le_mul_of_nonneg_right hconst (abs_nonneg (x-y)))

lemma countable_nonzero_deriv_level (f : ℝ → ℝ) (c : ℝ) :
    ({t : ℝ | f t = c ∧ deriv f t ≠ 0}).Countable := by
  let s : Set ℝ := f ⁻¹' {c}
  have hsub : {t : ℝ | f t = c ∧ deriv f t ≠ 0} ⊆
      {t : ℝ | t ∈ s ∧ 𝓝[s ∩ Ioi t] t = ⊥} := by
    intro t ht
    have hdiff : DifferentiableAt ℝ f t := differentiableAt_of_deriv_ne_zero ht.2
    have hder : HasDerivAt f (deriv f t) t := hdiff.hasDerivAt
    have hlittle := hder.isLittleO
    have hbound : ∀ᶠ y : ℝ in 𝓝 t,
        ‖f y - f t - (y-t) * deriv f t‖ ≤ (|deriv f t| / 2) * |y-t| := by
      apply hlittle.def
      have hpos : 0 < |deriv f t| := abs_pos.mpr ht.2
      exact half_pos hpos
    have hset : {y : ℝ | ‖f y - f t - (y-t) * deriv f t‖ ≤
        (|deriv f t| / 2) * |y-t|} ∈ 𝓝 t := hbound
    obtain ⟨U, hUsub, hUopen, htU⟩ := mem_nhds_iff.1 hset
    have hUn : U ∈ 𝓝 t := hUopen.mem_nhds htU
    have hright : 𝓝[s ∩ Ioi t] t = ⊥ := by
      apply bot_unique
      have hempty : (∅ : Set ℝ) ∈ 𝓝[s ∩ Ioi t] t := by
        apply (mem_nhdsWithin_iff_exists_mem_nhds_inter).2
        refine ⟨U, hUn, ?_⟩
        intro y hy
        exfalso
        have hyU : y ∈ U := hy.1
        have hyS : f y = c := hy.2.1
        have hyneq : y ≠ t := ne_of_gt hy.2.2
        have hineq := hUsub hyU
        change ‖f y - f t - (y-t) * deriv f t‖ ≤ (|deriv f t| / 2) * |y-t| at hineq
        have hzero : f y - f t - (y-t) * deriv f t = -(y-t) * deriv f t := by
          rw [hyS, ht.1]
          ring
        rw [hzero] at hineq
        have habs : |(y-t) * deriv f t| = |y-t| * |deriv f t| := abs_mul _ _
        rw [Real.norm_eq_abs] at hineq
        have hineq' : |(y-t) * deriv f t| ≤ (|deriv f t| / 2) * |y-t| := by
          simpa [neg_mul, abs_sub_comm] using hineq
        rw [habs] at hineq'
        have hprod : 0 < |y-t| * |deriv f t| :=
          mul_pos (abs_pos.mpr (sub_ne_zero.mpr hyneq)) (abs_pos.mpr ht.2)
        nlinarith [hineq']
      rw [Filter.le_def]
      intro A hA
      exact Filter.mem_of_superset hempty (empty_subset _)
    exact ⟨ht.1, hright⟩
  exact (countable_setOfPred_isolated_right_within (s := s)).mono hsub

lemma ae_deriv_zero_on_level {f : ℝ → ℝ} {c : ℝ} :
    ∀ᵐ t ∂volume, f t = c → deriv f t = 0 := by
  have hc := countable_nonzero_deriv_level f c
  have hzero : volume {t : ℝ | f t = c ∧ deriv f t ≠ 0} = 0 := hc.measure_zero volume
  rw [ae_iff]
  have hset : {t : ℝ | ¬(f t = c → deriv f t = 0)} =
      {t : ℝ | f t = c ∧ deriv f t ≠ 0} := by
    ext t
    simp only [mem_setOf_eq]
    tauto
  rw [hset]
  exact hzero

lemma lipschitz_comp_hasDerivAt_zero {g : ℝ → ℝ} {f : ℝ → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) {t : ℝ} (hf : HasDerivAt f 0 t) :
    HasDerivAt (g ∘ f) 0 t := by
  apply HasDerivAt.of_isLittleO
  have hsmall : (fun s => f s - f t) =o[𝓝 t] (fun s => s - t) := by
    simpa using hf.isLittleO
  have hbig : (fun s => g (f s) - g (f t)) =O[𝓝 t]
      (fun s => f s - f t) := by
    apply IsBigO.of_bound (K : ℝ)
    filter_upwards [] with s
    have hdist := hg.dist_le_mul (f s) (f t)
    simpa [Real.dist_eq] using hdist
  have hcomp := hbig.trans_isLittleO hsmall
  simpa [Function.comp_def] using hcomp

lemma wCutoff_hasDerivAt_inner {a x : ℝ} (ha : 0 < a)
    (hinner : |x| < deltaCutoff a) :
    HasDerivAt (wCutoff a) 0 x := by
  have hd : 0 < deltaCutoff a := deltaCutoff_pos ha
  have hcontarg : ContinuousAt (fun y : ℝ => |y| / deltaCutoff a) x :=
    (continuousAt_id.abs).div_const _
  have evarg : ∀ᶠ y : ℝ in 𝓝 x, |y| / deltaCutoff a < 1 := by
    change (fun y : ℝ => |y| / deltaCutoff a) ⁻¹' Iio 1 ∈ 𝓝 x
    apply hcontarg.preimage_mem_nhds
    apply isOpen_Iio.mem_nhds
    change |x| / deltaCutoff a < 1
    rw [div_lt_iff₀ hd]
    nlinarith
  have evconst :
      (wCutoff a) =ᶠ[𝓝 x] (fun _ : ℝ => (-1/2 : ℝ)) := by
    filter_upwards [evarg] with y hya
    have hnon : 0 ≤ |y| / deltaCutoff a := by positivity
    have hlog : Real.log (|y| / deltaCutoff a) ≤ 0 := Real.log_nonpos hnon hya.le
    simp [wCutoff, logPlusCutoff, max_eq_right hlog]
  exact (hasDerivAt_const x (-1/2)).congr_of_eventuallyEq evconst

lemma trajectory_w_comp_deriv {k : ℕ} {T a : ℝ} (ha : 0 < a) (hT : 0 ≤ T) (γ : Trajectory k T) :
    ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      deriv (fun s => wCutoff a (x (γ.path s))) t =
        deriv (wCutoff a) (x (γ.path t)) * γ.controlU t := by
  let X : ℝ → ℝ := fun s => x (γ.path s)
  have hplus := ae_deriv_zero_on_level (f := X) (c := deltaCutoff a)
  have hminus := ae_deriv_zero_on_level (f := X) (c := -deltaCutoff a)
  filter_upwards [γ.equation, hplus, hminus] with t ht hplus hminus
  intro htI
  have htI' : t ∈ Ioc 0 T := by simpa [uIoc, hT] using htI
  have hX : HasDerivAt X (γ.controlU t) t := by
    simpa [X, rhs_x] using (ht htI' 0)
  by_cases hinner : |X t| < deltaCutoff a
  · have hw := wCutoff_hasDerivAt_inner ha hinner
    have hc := hw.comp t hX
    have hwd0 : deriv (wCutoff a) (X t) = 0 := wCutoff_deriv_inner ha hinner
    have hwd0' : deriv (wCutoff a) (x (γ.path t)) = 0 := by simpa [X] using hwd0
    calc
      deriv (fun s => wCutoff a (x (γ.path s))) t = 0 := by
        simpa [X, Function.comp_def] using hc.deriv
      _ = deriv (wCutoff a) (x (γ.path t)) * γ.controlU t := by rw [hwd0']; ring
  · by_cases houter : deltaCutoff a < |X t|
    · have hxne : X t ≠ 0 := by
        intro hx0
        apply hinner
        simp [hx0, deltaCutoff_pos ha]
      have hident := wCutoff_deriv_mul_outer ha hxne houter
      have hwne : wCutoff a (X t) ≠ 0 := by
        dsimp [wCutoff]
        have hden : 2 + logPlusCutoff (|X t| / deltaCutoff a) ≠ 0 := by
          have : 0 ≤ logPlusCutoff (|X t| / deltaCutoff a) := le_max_right _ _
          linarith
        exact div_ne_zero (by norm_num) hden
      have hderne : deriv (wCutoff a) (X t) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hident
        exact (pow_ne_zero 2 hwne) hident.symm
      have hwdiff : DifferentiableAt ℝ (wCutoff a) (X t) :=
        differentiableAt_of_deriv_ne_zero hderne
      have hc := hwdiff.hasDerivAt.comp t hX
      simpa [X, Function.comp_def] using hc.deriv
    · have heq : |X t| = deltaCutoff a := by
        have hle : |X t| ≤ deltaCutoff a := le_of_not_gt houter
        exact le_antisymm hle (le_of_not_gt hinner)
      have hzero : X t = deltaCutoff a ∨ X t = -deltaCutoff a := by
        rw [abs_eq (le_of_lt (deltaCutoff_pos ha))] at heq
        exact heq
      have hderzero : deriv X t = 0 := by
        rcases hzero with hzero | hzero
        · exact hplus hzero
        · exact hminus hzero
      have hu0 : γ.controlU t = 0 := by
        have := hX.deriv
        simpa [hderzero] using this.symm
      have hX0 : HasDerivAt X 0 t := by simpa [hu0] using hX
      have hc := lipschitz_comp_hasDerivAt_zero (wCutoff_lipschitzWith ha) hX0
      convert hc.deriv using 1 <;> simp [X, Function.comp_def, hu0]

end
end FourDimensionalSTLC

namespace FourDimensionalSTLC
open MeasureTheory Set Filter Topology Asymptotics
noncomputable section

lemma trajectory_barrier_ac {k : ℕ} {T a : ℝ} (ha : 0 < a) (γ : Trajectory k T) :
    AbsolutelyContinuousOnInterval
      (fun t => x (γ.path t) * wCutoff a (x (γ.path t)) * (y (γ.path t))^2) 0 T := by
  have hx : AbsolutelyContinuousOnInterval (fun t => x (γ.path t)) 0 T := γ.ac 0
  have hy : AbsolutelyContinuousOnInterval (fun t => y (γ.path t)) 0 T := γ.ac 1
  have hw : AbsolutelyContinuousOnInterval
      (fun t => wCutoff a (x (γ.path t))) 0 T := by
    simpa [Function.comp_def] using
      (wCutoff_lipschitzWith ha).comp_absolutelyContinuousOnInterval hx
  have hy2 : AbsolutelyContinuousOnInterval (fun t => (y (γ.path t))^2) 0 T := by
    convert hy.mul hy using 1
    funext t
    simp [pow_two]
  have hxy : AbsolutelyContinuousOnInterval
      (fun t => x (γ.path t) * wCutoff a (x (γ.path t))) 0 T := by
    convert hx.mul hw using 1 <;> funext t <;> rfl
  convert hxy.mul hy2 using 1 <;> funext t <;> ring

lemma trajectory_barrier_deriv {k : ℕ} {T a : ℝ} (ha : 0 < a) (hT : 0 ≤ T)
    (γ : Trajectory k T) :
    ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      HasDerivAt
        (fun s => x (γ.path s) * wCutoff a (x (γ.path s)) * (y (γ.path s))^2)
        (γ.controlU t * (wCutoff a (x (γ.path t)) +
          x (γ.path t) * deriv (wCutoff a) (x (γ.path t))) * (y (γ.path t))^2 +
          2 * x (γ.path t) * wCutoff a (x (γ.path t)) * y (γ.path t) * h (γ.path t)) t := by
  let X : ℝ → ℝ := fun s => x (γ.path s)
  let Y : ℝ → ℝ := fun s => y (γ.path s)
  let W : ℝ → ℝ := fun s => wCutoff a (X s)
  have hWac : AbsolutelyContinuousOnInterval W 0 T := by
    simpa [W, X, Function.comp_def] using
      (wCutoff_lipschitzWith ha).comp_absolutelyContinuousOnInterval (γ.ac 0)
  have hWdiff := hWac.ae_differentiableAt
  have hWder := trajectory_w_comp_deriv ha hT γ
  filter_upwards [γ.equation, hWdiff, hWder] with t ht htd htw
  intro htI
  have htI' : t ∈ Ioc 0 T := by simpa [uIoc, hT] using htI
  have htcc : t ∈ uIcc 0 T := by
    rw [uIcc_of_le hT]
    exact ⟨htI'.1.le, htI'.2⟩
  have hX : HasDerivAt X (γ.controlU t) t := by
    simpa [X, rhs_x] using (ht htI' 0)
  have hY : HasDerivAt Y (h (γ.path t)) t := by
    simpa [Y, rhs_y] using (ht htI' 1)
  have hW : HasDerivAt W (deriv W t) t := (htd htcc).hasDerivAt
  have hWval : deriv W t = deriv (wCutoff a) (X t) * γ.controlU t := htw htI
  have hW' : HasDerivAt W (deriv (wCutoff a) (X t) * γ.controlU t) t := by
    simpa [hWval] using hW
  have hY2 : HasDerivAt (fun s => (Y s)^2) (2 * Y t * h (γ.path t)) t := by
    have hh := hY.mul hY
    convert hh using 1
    · funext s; simp [pow_two]
    · simp [Y]
      ring
  have hXYW := hX.mul hW'
  have hprod := hXYW.mul hY2
  convert hprod using 1 <;> simp [X, Y, W, Function.comp_def] <;> ring

end
end FourDimensionalSTLC


namespace FourDimensionalSTLC
open MeasureTheory Set Filter Topology Asymptotics
noncomputable section

lemma rough_zero_inner_lower (p : State) (hx : |x p| ≤ 1/8) :
    -2 * (x p)^2 * (h p)^2 ≤
      squareCost 0 p + 2 * x p * (-1/2 : ℝ) * y p * h p -
        (x p)^2 * (y p)^2 := by
  have hx2abs := (sq_le_sq₀ (abs_nonneg (x p)) (by norm_num : 0 ≤ (1/8 : ℝ))).2 hx
  have hx2 : (x p)^2 ≤ (1/8 : ℝ)^2 := by simpa [sq_abs] using hx2abs
  have hs := sq_nonneg (2 * x p * h p + (3/2 : ℝ) * y p)
  have hc : 0 ≤ (41/8 - (x p)^2) * (y p)^2 := by
    apply mul_nonneg
    · nlinarith [hx2]
    · exact sq_nonneg _
  have hid : 0 = (3/2 : ℝ) * (2 * x p * h p + (3/2 : ℝ) * y p)^2 +
      (41/8 - (x p)^2) * (y p)^2 -
      ((squareCost 0 p + 2 * x p * (-1/2 : ℝ) * y p * h p -
        (x p)^2 * (y p)^2) + 2 * (x p)^2 * (h p)^2) := by
    simp [squareCost, qPlus, qMinus]
    ring
  nlinarith [hc, hs, hid]

lemma trajectory_rough_ae {k : ℕ} {T a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1/8)
    (hT : 0 ≤ T) (γ : Trajectory k T)
    (hxa : ∀ t ∈ Ioc 0 T, |x (γ.path t)| ≤ a) :
    ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      -2 * (deltaCutoff a)^2 * (h (γ.path t))^2 ≤
        squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2 +
          deriv (fun s => x (γ.path s) * wCutoff a (x (γ.path s)) *
            (y (γ.path s))^2) t := by
  let X : ℝ → ℝ := fun s => x (γ.path s)
  have hlevplus := ae_deriv_zero_on_level (f := X) (c := deltaCutoff a)
  have hlevminus := ae_deriv_zero_on_level (f := X) (c := -deltaCutoff a)
  have hP := trajectory_barrier_deriv ha hT γ
  filter_upwards [hP, γ.equation, γ.controls.2.2, hlevplus, hlevminus] with
    t hP ht hctl hlevplus hlevminus
  intro htI
  have htI' : t ∈ Ioc 0 T := by simpa [uIoc, hT] using htI
  have hp := hP htI
  have hderP := hp.deriv
  have hu : |γ.controlU t| ≤ 1 := hctl ⟨htI'.1.le, htI'.2⟩ |>.1
  have hha := hxa t htI'
  let p : State := γ.path t
  let w : ℝ := wCutoff a (x p)
  let D : ℝ := x p * deriv (wCutoff a) (x p)
  have hwbd := wCutoff_bounds ha (x := x p)
  have hxa2 : (x p)^2 ≤ w^2 / 2 := by
    have hlow := wCutoff_abs_lower ha ha8 hha
    have hx2abs := (sq_le_sq₀ (abs_nonneg (x p)) (by positivity : 0 ≤ a)).2 hha
    have hx2 : (x p)^2 ≤ a^2 := by simpa [sq_abs] using hx2abs
    have hlow' : 2 * a ≤ |w| := by simpa [w, x, p] using hlow
    have hw2abs := (sq_le_sq₀ (by positivity : 0 ≤ 2*a) (abs_nonneg w)).2 hlow'
    have hw2 : (2*a)^2 ≤ w^2 := by simpa [sq_abs] using hw2abs
    have hw2' : 4 * a^2 ≤ w^2 := by nlinarith [hw2]
    have hw2'' : 2 * a^2 ≤ w^2 / 2 := by nlinarith [hw2']
    change (x p)^2 ≤ w^2 / 2
    nlinarith [hw2'', hx2]
  have hinner_or_outer_or_cut : |x p| < deltaCutoff a ∨
      deltaCutoff a < |x p| ∨ |x p| = deltaCutoff a := by
    by_cases hi : |x p| < deltaCutoff a
    · exact Or.inl hi
    · by_cases ho : deltaCutoff a < |x p|
      · exact Or.inr (Or.inl ho)
      · exact Or.inr (Or.inr (le_antisymm (le_of_not_gt ho) (le_of_not_gt hi)))
  rcases hinner_or_outer_or_cut with hinner | houter | hcut
  · have hd0 : D = 0 := by
      dsimp [D, x, p]
      have hi' : |γ.path t 0| < deltaCutoff a := by simpa [x, p] using hinner
      rw [wCutoff_deriv_inner ha hi']
      ring
    have hwin : w = -1/2 := by
      change wCutoff a (x p) = -1/2
      rw [wCutoff, logPlusCutoff]
      have hnon : 0 ≤ |x p| / deltaCutoff a :=
        div_nonneg (abs_nonneg _) (le_of_lt (deltaCutoff_pos ha))
      have hlog : Real.log (|x p| / deltaCutoff a) ≤ 0 := by
        apply Real.log_nonpos hnon
        apply (div_le_iff₀ (deltaCutoff_pos ha)).2
        linarith [hinner]
      rw [max_eq_right hlog]
      norm_num
    have hplus : w^2 * (y p)^2 / 2 - 2 * (deltaCutoff a)^2 * (h p)^2 ≤ barrierExpr p 1 w D := by
      rw [barrierExpr_one, hd0, hwin]
      have hh := rough_plus_inner_lower p
      have hxinner_abs := (sq_le_sq₀ (abs_nonneg (x p))
        (le_of_lt (deltaCutoff_pos ha))).2 (le_of_lt hinner)
      have hxinner : (x p)^2 ≤ (deltaCutoff a)^2 := by simpa [sq_abs] using hxinner_abs
      nlinarith [hh, hxinner]
    have hminus : w^2 * (y p)^2 / 2 - 2 * (deltaCutoff a)^2 * (h p)^2 ≤ barrierExpr p (-1) w D := by
      rw [barrierExpr_neg_one, hd0]
      have hh := rough_minus_lower p w 0 hwbd.1 hwbd.2 (by norm_num) (by nlinarith [sq_nonneg w])
      nlinarith [hh, sq_nonneg (h p), sq_nonneg (deltaCutoff a)]
    have hbar := barrierExpr_lower_of_endpoints p (γ.controlU t) w D
      (w^2 * (y p)^2 / 2 - 2 * (deltaCutoff a)^2 * (h p)^2) hu hplus hminus
    have hmain : -2 * (deltaCutoff a)^2 * (h (γ.path t))^2 ≤
        squareCost (γ.controlU t) (γ.path t) -
        (x (γ.path t))^2 * (y (γ.path t))^2 +
        deriv (fun s => x (γ.path s) * wCutoff a (x (γ.path s)) *
          (y (γ.path s))^2) t := by
      rw [hderP]
      have hxy0 : (x p)^2 * (y p)^2 ≤ (w^2 / 2) * (y p)^2 :=
        mul_le_mul_of_nonneg_right hxa2 (sq_nonneg (y p))
      have hxy : (x p)^2 * (y p)^2 ≤ w^2 * (y p)^2 / 2 := by
        nlinarith [hxy0]
      have hbar' : w^2 * (y p)^2 / 2 - 2 * (deltaCutoff a)^2 * (h p)^2 ≤
          squareCost (γ.controlU t) p +
            γ.controlU t * (w + x p * deriv (wCutoff a) (x p)) * (y p)^2 +
              2 * x p * w * y p * h p := by
        dsimp [barrierExpr, D] at hbar
        simpa only [x, y, h] using hbar
      dsimp [p, w, D] at hbar' hxy ⊢
      nlinarith [hbar', hxy]
    exact hmain
  · have hxne : x p ≠ 0 := by
      intro hx0
      have hxabs : |x p| = 0 := abs_eq_zero.mpr hx0
      have : |x p| < deltaCutoff a := by rw [hxabs]; exact deltaCutoff_pos ha
      exact (not_lt_of_ge (le_of_lt houter)) this
    have hd : D = w^2 := by
      dsimp [D, w]
      simpa using (wCutoff_deriv_mul_outer ha hxne houter)
    have hplus : w^2 * (y p)^2 / 2 - 2 * (deltaCutoff a)^2 * (h p)^2 ≤ barrierExpr p 1 w D := by
      rw [barrierExpr_one]
      have hh := rough_plus_outer_lower p w D hd
      nlinarith [hh, sq_nonneg (h p), sq_nonneg (deltaCutoff a)]
    have hminus : w^2 * (y p)^2 / 2 - 2 * (deltaCutoff a)^2 * (h p)^2 ≤ barrierExpr p (-1) w D := by
      rw [barrierExpr_neg_one]
      have hh := rough_minus_lower p w D hwbd.1 hwbd.2 (by nlinarith [sq_nonneg w]) (by nlinarith [hd])
      nlinarith [hh, sq_nonneg (h p), sq_nonneg (deltaCutoff a)]
    have hbar := barrierExpr_lower_of_endpoints p (γ.controlU t) w D
      (w^2 * (y p)^2 / 2 - 2 * (deltaCutoff a)^2 * (h p)^2) hu hplus hminus
    have hmain : -2 * (deltaCutoff a)^2 * (h (γ.path t))^2 ≤
        squareCost (γ.controlU t) (γ.path t) -
        (x (γ.path t))^2 * (y (γ.path t))^2 +
        deriv (fun s => x (γ.path s) * wCutoff a (x (γ.path s)) *
          (y (γ.path s))^2) t := by
      rw [hderP]
      have hxy0 : (x p)^2 * (y p)^2 ≤ (w^2 / 2) * (y p)^2 :=
        mul_le_mul_of_nonneg_right hxa2 (sq_nonneg (y p))
      have hxy : (x p)^2 * (y p)^2 ≤ w^2 * (y p)^2 / 2 := by
        nlinarith [hxy0]
      have hbar' : w^2 * (y p)^2 / 2 - 2 * (deltaCutoff a)^2 * (h p)^2 ≤
          squareCost (γ.controlU t) p +
            γ.controlU t * (w + x p * deriv (wCutoff a) (x p)) * (y p)^2 +
              2 * x p * w * y p * h p := by
        dsimp [barrierExpr, D] at hbar
        simpa only [x, y, h] using hbar
      dsimp [p, w, D] at hbar' hxy ⊢
      nlinarith [hbar', hxy]
    exact hmain
  · have hzero : γ.controlU t = 0 := by
      have hderx' : deriv X t = γ.controlU t := by
        simpa [X, rhs_x] using (ht htI' 0).deriv
      have hlev : deriv X t = 0 := by
        rcases (abs_eq (le_of_lt (deltaCutoff_pos ha))).mp hcut with h | h
        · exact hlevplus h
        · exact hlevminus h
      calc
        γ.controlU t = deriv X t := hderx'.symm
        _ = 0 := hlev
    have hbar := rough_zero_inner_lower p (by linarith [hha, ha8])
    dsimp [p, w, D] at hbar hderP ⊢
    have hwval : wCutoff a (x p) = -1/2 := by
      have hratio : |x p| / deltaCutoff a = 1 := by
        rw [hcut]
        exact div_self (ne_of_gt (deltaCutoff_pos ha))
      rw [wCutoff, logPlusCutoff, hratio]
      norm_num
    rw [hzero] at hderP ⊢
    simp at hderP
    have hxcut := (sq_le_sq₀ (abs_nonneg (x p))
      (le_of_lt (deltaCutoff_pos ha))).2 (le_of_eq hcut)
    have hxcut_eq : (x p)^2 = (deltaCutoff a)^2 := by
      rw [← sq_abs, hcut]
    have hxy : (x p)^2 * (y p)^2 ≤ (deltaCutoff a)^2 * (y p)^2 := by
      have hxcut' : (x p)^2 ≤ (deltaCutoff a)^2 := by simpa [sq_abs] using hxcut

      exact mul_le_mul_of_nonneg_right hxcut' (sq_nonneg _)
    have hwval' : wCutoff a (γ.path t 0) = -1/2 := by simpa [p, x] using hwval
    rw [hwval'] at hderP
    have hxy' : (γ.path t 0)^2 * (γ.path t 1)^2 ≤
        (deltaCutoff a)^2 * (γ.path t 1)^2 := by simpa [p, x, y] using hxy
    have hxcut_eq' : (γ.path t 0)^2 = (deltaCutoff a)^2 := by
      simpa [p, x] using hxcut_eq
    nlinarith [hbar, hderP, hxy', hxcut_eq', sq_nonneg (h p)]

end
end FourDimensionalSTLC


namespace FourDimensionalSTLC
open MeasureTheory Set Filter Topology Asymptotics
noncomputable section

lemma trajectory_rough_integral_lower {k : ℕ} {T a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1/8)
    (hT : 0 ≤ T) (γ : Trajectory k T)
    (hxa : ∀ t ∈ Ioc 0 T, |x (γ.path t)| ≤ a)
    (hxend : x γ.endpoint = 0) :
    -(2 * (deltaCutoff a)^2 * T^3 / 3) ≤
      ∫ t in 0..T, squareCost (γ.controlU t) (γ.path t) -
        (x (γ.path t))^2 * (y (γ.path t))^2 := by
  let P : ℝ → ℝ := fun t => x (γ.path t) * wCutoff a (x (γ.path t)) *
    (y (γ.path t))^2
  let base : ℝ → ℝ := fun t => squareCost (γ.controlU t) (γ.path t) -
    (x (γ.path t))^2 * (y (γ.path t))^2
  let f : ℝ → ℝ := fun t => -(2 * (deltaCutoff a)^2) * (h (γ.path t))^2
  let g : ℝ → ℝ := fun t => base t + deriv P t
  have hrough := trajectory_rough_ae ha ha8 hT γ hxa
  have hbaseI : IntervalIntegrable base volume 0 T := by
    simpa [base] using trajectory_base_integrable γ hT
  have hPac := trajectory_barrier_ac ha γ
  have hderI : IntervalIntegrable (deriv P) volume 0 T := by
    simpa [P] using hPac.intervalIntegrable_deriv
  have hgI : IntervalIntegrable g volume 0 T := by
    exact hbaseI.add hderI
  have hfI : IntervalIntegrable f volume 0 T := by
    have hc : ContinuousOn (fun t => (h (γ.path t))^2) (uIcc 0 T) :=
      ((γ.ac 2).continuousOn.pow 2)
    simpa [f] using (hc.const_mul (-(2 * (deltaCutoff a)^2))).intervalIntegrable
  have hfg : f ≤ᵐ[volume.restrict (Icc 0 T)] g := by
    apply (ae_restrict_iff' (μ := volume) measurableSet_Icc).2
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hrough, hne] with t ht hne0
    intro htIcc
    have htIoc : t ∈ Ioc 0 T :=
      ⟨lt_of_le_of_ne htIcc.1 (Ne.symm hne0), htIcc.2⟩
    have ht' := ht (by simpa [uIoc, hT] using htIoc)
    simpa [f, g, base, P] using ht'
  have hmono := intervalIntegral.integral_mono_ae_restrict (μ := volume) hT hfI hgI hfg
  have hh := h_sq_integral_bound γ hT
  rw [show (∫ t in 0..T, f t) = -(2 * (deltaCutoff a)^2) *
      (∫ t in 0..T, (h (γ.path t))^2) by
    simp [f, intervalIntegral.integral_const_mul]] at hmono
  have hcoef : -(2 * (deltaCutoff a)^2) ≤ 0 := by
    have : 0 ≤ 2 * (deltaCutoff a)^2 := by positivity
    exact neg_nonpos.mpr this
  have hcalc0 := mul_le_mul_of_nonpos_left hh hcoef
  have hcalc : -(2 * (deltaCutoff a)^2 * T^3 / 3) ≤
      -(2 * (deltaCutoff a)^2) *
        (∫ t in 0..T, (h (γ.path t))^2) := by
    nlinarith [hcalc0]
  have hPint := hPac.integral_deriv_eq_sub
  have hx0 : x (γ.path 0) = 0 := by simp [γ.initial]
  have hxT : x (γ.path T) = 0 := by simpa [Trajectory.endpoint] using hxend
  have hP0 : P 0 = 0 := by
    change x (γ.path 0) * wCutoff a (x (γ.path 0)) * (y (γ.path 0))^2 = 0
    rw [hx0]
    ring
  have hPT : P T = 0 := by
    change x (γ.path T) * wCutoff a (x (γ.path T)) * (y (γ.path T))^2 = 0
    rw [hxT]
    ring
  have hderzero : (∫ t in 0..T, deriv P t) = 0 := by
    have hhP : (∫ t in 0..T, deriv P t) = P T - P 0 := by
      simpa [P] using hPint
    rw [hhP, hPT, hP0]
    simp
  have hadd : (∫ t in 0..T, g t) =
      (∫ t in 0..T, base t) + (∫ t in 0..T, deriv P t) := by
    exact intervalIntegral.integral_add hbaseI hderI
  have hgeq : (∫ t in 0..T, g t) = (∫ t in 0..T, base t) := by
    rw [hadd, hderzero, add_zero]
  have hfinal : -(2 * (deltaCutoff a)^2 * T^3 / 3) ≤ ∫ t in 0..T, g t :=
    le_trans hcalc hmono
  rw [hgeq] at hfinal
  simpa [base] using hfinal


end
end FourDimensionalSTLC


namespace FourDimensionalSTLC
open MeasureTheory Set Filter Topology Asymptotics
noncomputable section

lemma exp_neg_poly_bound {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 0 < a) :
    Real.exp (-1/(2*a)) ≤ (Nat.factorial (2*k-1) : ℝ) * (2*a)^(2*k-1) := by
  let n : ℕ := 2*k-1
  have hn : 0 < n := by dsimp [n]; omega
  have hx : 0 ≤ (1/(2*a) : ℝ) := by positivity
  have hpow := Real.pow_div_factorial_le_exp (1/(2*a)) hx n
  have hA : 0 < (1/(2*a))^n / (Nat.factorial n : ℝ) := by positivity
  have hinv := one_div_le_one_div_of_le hA hpow
  calc
    Real.exp (-1/(2*a)) = 1 / Real.exp (1/(2*a)) := by
      rw [show -1/(2*a) = -(1/(2*a)) by ring, Real.exp_neg]
      simp [one_div]
    _ ≤ 1 / ((1/(2*a))^n / (Nat.factorial n : ℝ)) := hinv
    _ = (Nat.factorial n : ℝ) * (2*a)^n := by
      have hcancel : (1 / (2*a))^n * (2*a)^n = 1 := by
        rw [← mul_pow]
        field_simp [ha.ne']
        simp
      field_simp [ha.ne', Nat.factorial_ne_zero]
      nlinarith [hcancel]
    _ = (Nat.factorial (2*k-1) : ℝ) * (2*a)^(2*k-1) := by rfl

end
end FourDimensionalSTLC
