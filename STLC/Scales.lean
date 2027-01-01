module

public import STLC.Weight
public import STLC.SmallTime

@[expose] public section

/-!
The sharp comparison with a fixed exponent L below 224/9.
The denominator of U is p + c T² log x. A strict margin in L allows
fixed choices c > 1/4 and p < 56/9. We only need L close to 224/9.
-/
noncomputable section
open Filter Real Set
open scoped Topology
namespace STLC.Sharp

def δ (L T : ℝ) := exp (-(L / T ^ 2))
def B (L T : ℝ) := 8 * L / T ^ 2
def ε (c : ℝ) := 1 - 1 / (4 * c)
def M (T : ℝ) := 9 / 56 * T ^ 2
def den (p c T x : ℝ) := p + c * T ^ 2 * log x
def U (p c T x : ℝ) := T ^ 2 / den p c T x
def V (x r : ℝ) := 9 / 56 * (r + x) ^ 2 - x ^ 2 / 2
def W (p c T x r : ℝ) := V x r + (U p c T x - M T)

structure Params (L p c : ℝ) : Prop where
  near : 23 < L
  cap : p < 56 / 9
  reserve : 1 / 4 < c
  gap : c * L < p

structure Ready (L p c T : ℝ) : Prop extends Params L p c where
  pos : 0 < T
  small : T ≤ 1
  head : T ≤ p - c * L
  slack : T ^ 2 ≤ 1 / p - 9 / 56
  fit : 2 * T ^ 4 * (5 + B L T) ≤ 1
  absorb : 100000000 * T ≤ ε c

variable {L p c T x r : ℝ}

lemma choose_params (hl : 23 < L) (hu : L < 224 / 9) : ∃ p c, Params L p c := by
  obtain ⟨p, hp, hp'⟩ := exists_between (show L / 4 < (56 : ℝ) / 9 by linarith)
  have h : 0 < L := by linarith
  obtain ⟨c, hc, hc'⟩ := exists_between (show 1 / 4 < p / L by
    rw [lt_div_iff₀ h]; linarith)
  exact ⟨p, c, hl, hp', hc, (lt_div_iff₀ h).mp hc'⟩

namespace Params
variable (g : Params L p c)
include g

lemma lpos : 0 < L := by linarith [g.near]
lemma cpos : 0 < c := by linarith [g.reserve]
lemma ppos : 0 < p := (mul_pos g.cpos g.lpos).trans g.gap
lemma csmall : c ≤ 1 / 2 := by nlinarith [g.near, g.gap, g.cap]
lemma thin : p - c * L ≤ 1 := by nlinarith [g.near, g.reserve, g.cap]
lemma eps_pos : 0 < ε c := sub_pos.mpr
  ((div_lt_iff₀ (by linarith [g.cpos] : 0 < 4 * c)).mpr (by linarith [g.reserve]))

theorem eventually_ready : ∀ᶠ T : ℝ in 𝓝[>] 0, Ready L p c T := by
  have hgap : 0 < p - c * L := sub_pos.mpr g.gap
  have hs : 0 < 1 / p - 9 / 56 := sub_pos.mpr ((lt_div_iff₀ g.ppos).mpr (by linarith [g.cap]))
  have h₁ : Tendsto (fun T : ℝ => T ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using right_zero.pow 2
  have h₂ : Tendsto (fun T : ℝ => 10 * T ^ 4 + 16 * L * T ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((right_zero.pow 4).const_mul 10).add (h₁.const_mul (16 * L)))
  have h₃ : Tendsto (fun T : ℝ => 100000000 * T) (𝓝[>] 0) (𝓝 0) := by
    simpa using right_zero.const_mul 100000000
  filter_upwards [right_pos, right_zero.eventually_lt_const zero_lt_one,
    right_zero.eventually_lt_const hgap, h₁.eventually_lt_const hs, h₂.eventually_lt_const zero_lt_one,
    h₃.eventually_lt_const g.eps_pos] with T ht h1 h2 h3 h4 h5
  refine ⟨g, ht, h1.le, h2.le, h3.le, ?_, h5.le⟩
  exact le_trans (le_of_eq (show 2 * T ^ 4 * (5 + B L T) = 10 * T ^ 4 + 16 * L * T ^ 2 by
    unfold B; field_simp; ring)) h4.le

end Params

lemma δ_pos (L T : ℝ) : 0 < δ L T := exp_pos _
lemma log_δ (L T : ℝ) : log (δ L T) = -(L / T ^ 2) := log_exp _

namespace Ready
variable (g : Ready L p c T)
include g

lemma cut_small : 2 * δ L T ≤ T ^ 4 := by
  have ht := g.pos
  have hl := g.lpos
  have h := Real.pow_div_factorial_le_exp (L / T ^ 2) (by positivity) 2
  norm_num at h
  rw [δ, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ T ^ 4))
  field_simp
  nlinarith [g.near]

lemma B_pos : 0 ≤ B L T := by
  have := g.lpos
  unfold B
  positivity

omit g in
lemma exp_B : exp (-(B L T)) = (δ L T) ^ 8 := by
  unfold δ B
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

lemma rough_small (hx : |x| = δ L T) : Rough.weight (B L T) x ≤ T ^ 2 / 2 := by
  have ht := g.pos
  have hx2 : x ^ 2 = exp (-2 * L / T ^ 2) := by
    rw [← sq_abs, hx, δ, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have he : x ^ 2 * exp (B L T) = exp (6 * L / T ^ 2) := by
    rw [hx2, ← exp_add, B]
    congr 1
    ring
  have hlo := log_le_log (exp_pos (6 * L / T ^ 2))
    (show exp (6 * L / T ^ 2) ≤ 1 + x ^ 2 * exp (B L T) by rw [he]; linarith)
  rw [log_exp] at hlo
  rw [Rough.weight, ← one_div, div_le_iff₀ (by linarith [Rough.den (B L T) x])]
  have h : 6 * L ≤ T ^ 2 * log (1 + x ^ 2 * exp (B L T)) := by
    rw [mul_comm (T ^ 2)]
    exact (div_le_iff₀ (by positivity)).mp hlo
  linarith [g.near, sq_nonneg T]

lemma denom_low (hx : δ L T ≤ x) : p - c * L ≤ den p c T x := by
  have ht := g.pos
  have hc := g.cpos
  have h := log_le_log (δ_pos L T) hx
  rw [log_δ] at h
  have hd : c * T ^ 2 * (-(L / T ^ 2)) = -(c * L) := by field_simp
  unfold den
  linarith only [hd, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c * T ^ 2)]

lemma denom_pos (hx : δ L T ≤ x) : 0 < den p c T x :=
  g.pos.trans_le (g.head.trans (g.denom_low hx))

lemma upper (hx : δ L T ≤ x) : U p c T x ≤ T := by
  rw [U, div_le_iff₀ (g.denom_pos hx)]
  nlinarith [g.pos, g.head.trans (g.denom_low hx)]

lemma spare (hx : δ L T ≤ x) (hx' : x ≤ 1) : M T ^ 2 ≤ U p c T x - M T := by
  have ht := g.pos
  have hc := g.cpos
  have hd : den p c T x ≤ p := by
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) (log_nonpos ((δ_pos L T).le.trans hx) hx'))
  have hu : T ^ 2 * (1 / p) ≤ U p c T x := by
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (g.denom_pos hx) hd
  unfold M
  linarith only [mul_le_mul_of_nonneg_left g.slack (sq_nonneg T), hu, pow_nonneg ht.le 4]

lemma slack_U (hx : δ L T ≤ x) (hx' : x ≤ 1) :
    2 * c * U p c T x ^ 2 ≤ 5 * (U p c T x - M T) := by
  have h := g.spare hx hx'
  have hn : 0 ≤ U p c T x - M T := (sq_nonneg _).trans h
  have hm : 0 ≤ M T := by unfold M; positivity
  have hle : U p c T x - M T ≤ 1 := by linarith [g.upper hx, g.small]
  have hs : (U p c T x - M T) ^ 2 ≤ U p c T x - M T := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right g.csmall (sq_nonneg (U p c T x)), h, hn,
    hs, sq_nonneg (U p c T x - M T - M T)]

lemma smooth_U : ContDiffOn ℝ 1 (U p c T) (Icc (δ L T) 1) := by
  have hlog : ContDiffOn ℝ 1 (fun x : ℝ => log x) (Icc (δ L T) 1) :=
    contDiffOn_id.log (fun _ hx => ((δ_pos L T).trans_le hx.1).ne')
  have hden : ContDiffOn ℝ 1 (den p c T) (Icc (δ L T) 1) :=
    contDiffOn_const.add (contDiffOn_const.mul hlog)
  exact contDiffOn_const.div hden (fun _ hx => (g.denom_pos hx.1).ne')

lemma dU (hx : δ L T ≤ x) :
    HasDerivAt (U p c T) (-(c * U p c T x ^ 2) / x) x := by
  have hdx := (δ_pos L T).trans_le hx
  have dd := (((hasDerivAt_id' x).log hdx.ne').const_mul (c * T ^ 2)).const_add p
  apply ((hasDerivAt_const x (T ^ 2)).fun_div dd (g.denom_pos hx).ne').congr_deriv
  simp only [U, den, div_pow]
  ring

lemma value_cut (hx : x = δ L T) : T ^ 2 / 2 ≤ W p c T x r := by
  subst x
  have ht := g.pos
  have he : den p c T (δ L T) = p - c * L := by
    rw [den, log_δ]; field_simp; ring
  have hu : T ^ 2 ≤ U p c T (δ L T) := by
    rw [U, le_div_iff₀ (g.denom_pos le_rfl), he]
    exact mul_le_of_le_one_right (sq_nonneg _) g.thin
  have hd : δ L T ≤ T / 2 := by
    have h := pow_le_of_le_one ht.le g.small (by norm_num : (4 : ℕ) ≠ 0)
    linarith [g.cut_small]
  unfold W V M
  nlinarith [δ_pos L T, sq_nonneg (r + δ L T)]

end Ready
end STLC.Sharp
