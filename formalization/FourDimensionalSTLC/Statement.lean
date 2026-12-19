import FourDimensionalSTLC.Barrier
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace FourDimensionalSTLC
open MeasureTheory Set Metric
noncomputable section

/-- The three polynomial vector fields of the paper, with `j=0` the drift and
`j=1,2` the two controlled fields.  Index `k=0` is the base system and `k≥1`
means the perturbation `x^(2k)e_z`. -/
def field (k : ℕ) : Fin 3 → State → State
  | 0 => pertDrift k
  | 1 => controlOne
  | 2 => controlTwo

def jetAgreement (k N : ℕ) : Prop :=
  ∀ (j : Fin 3) (n : ℕ), n ≤ N →
    iteratedFDeriv ℝ n (field k j) 0 = iteratedFDeriv ℝ n (field 0 j) 0

def sectionNonnegative (k : ℕ) : Prop :=
  ∃ Tₖ : ℝ, 0 < Tₖ ∧
    ∀ T : ℝ, 0 < T → T ≤ Tₖ →
      ∀ p ∈ Trajectory.reachable k T, x p = 0 → 0 ≤ z p

def finiteJetCounterexample : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, 1 ≤ k ∧ 2*k > N ∧ jetAgreement k N ∧
    ¬ Trajectory.stlc k

/-- The exact §1 theorem target.  This is a proposition declaration, rather than
an assumed theorem.  `Main.lean` prints it as the independent replay target. -/
def theorem1_1_statement : Prop :=
  Trajectory.stlc 0 ∧ (∀ k : ℕ, 1 ≤ k → sectionNonnegative k) ∧ finiteJetCounterexample

lemma base_height_formula (T : ℝ) :
    z ((negativeTrajectory 0 T).endpoint) = -T^7 / 28 :=
  negative_base_height T

lemma base_negative_endpoint_for_positive_time {T : ℝ} (hT : 0 < T) :
    z ((negativeTrajectory 0 T).endpoint) < 0 := by
  rw [base_height_formula]
  have hpow : 0 < T^7 := pow_pos hT 7
  linarith

lemma base_negative_endpoint_is_reachable {T : ℝ} (hT : 0 ≤ T) :
    (negativeTrajectory 0 T).endpoint ∈ Trajectory.reachable 0 T :=
  negative_base_endpoint_reachable T hT

lemma perturbation_height_formula {k : ℕ} (hk : 1 ≤ k) (T : ℝ) :
    z ((negativeTrajectory k T).endpoint) =
      -T^7 / 28 + T^(2*k+1) / (2*k+1) :=
  negative_height_for_perturbation k hk T

lemma perturbation_height_is_negative_for_k_ge_four
    {k : ℕ} (hk : 4 ≤ k) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1/2) :
    z ((negativeTrajectory k T).endpoint) < 0 := by
  rw [perturbation_height_formula (by omega : 1 ≤ k)]
  have hpow9 : T^(2*k+1) ≤ T^9 := by
    apply pow_le_pow_of_le_one hT.le (by linarith)
    omega
  have hsq : T^2 ≤ (1/2 : ℝ)^2 := by
    nlinarith [sq_nonneg (T - 1/2)]
  have hpow : T^(2*k+1) ≤ T^7 / 4 := by
    have hmul : T^9 ≤ T^7 * (1/2 : ℝ)^2 := by
      rw [show (9 : ℕ) = 7 + 2 by norm_num, pow_add]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith [hpow9, hmul]
  have hdenN : 9 ≤ 2*k+1 := by omega
  have hden : (9 : ℝ) ≤ 2*k+1 := by exact_mod_cast hdenN
  have hfrac₁ : T^(2*k+1) / (2*k+1) ≤ T^(2*k+1) / 9 := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    exact hden
  have hfrac₂ : T^(2*k+1) / 9 ≤ T^7 / 36 := by
    have := div_le_div_of_nonneg_right hpow (by norm_num : (0 : ℝ) ≤ 9)
    convert this using 1 <;> ring
  have hfrac : T^(2*k+1) / (2*k+1) ≤ T^7 / 36 := hfrac₁.trans hfrac₂
  have hT7 : 0 < T^7 := pow_pos hT 7
  nlinarith

lemma monomial_scalar_jet_replay (k N : ℕ) (hkn : 2*k > N) :
    ∀ n ≤ N, iteratedDeriv n (fun t : ℝ => t^(2*k)) 0 = 0 :=
  monomial_jet_degree k N hkn


lemma scalar_monomial_iteratedFDeriv_zero (k n : ℕ) (hn : n < 2*k) :
    iteratedFDeriv ℝ n (fun t : ℝ => t^(2*k)) 0 = 0 := by
  rw [iteratedFDeriv_eq_equiv_comp]
  simp [Function.comp_apply, monomial_iteratedDeriv_zero k n hn]

lemma coordinate_contDiff (i : Fin 4) (n : ℕ) :
    ContDiff ℝ n (fun p : State => p i) := by
  exact (ContinuousLinearMap.proj i : State →L[ℝ] ℝ).contDiff

lemma coordinate_monomial_iteratedFDeriv_zero (k n : ℕ) (hn : n < 2*k) :
    iteratedFDeriv ℝ n (fun p : State => (x p)^(2*k)) 0 = 0 := by
  let L : State →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hfun : (fun p : State => (x p)^(2*k)) =
      (fun t : ℝ => t^(2*k)) ∘ L := by
    funext p
    rfl
  rw [hfun, L.iteratedFDeriv_comp_right]
  · have hL0 : L 0 = 0 := by simp [L]
    rw [hL0, scalar_monomial_iteratedFDeriv_zero k n hn]
    rfl
  · exact (contDiff_id.pow (2*k) : ContDiff ℝ n (fun t : ℝ => t^(2*k)))
  · exact le_rfl

lemma vector_monomial_iteratedFDeriv_zero (k n : ℕ) (hn : n < 2*k) :
    iteratedFDeriv ℝ n (fun p : State => (x p)^(2*k) • ez) 0 = 0 := by
  have hcont : ContDiffAt ℝ n (fun p : State => (x p)^(2*k)) 0 := by
    let L : State →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    have hL : ContDiff ℝ n (fun t : ℝ => t^(2*k)) := contDiff_id.pow (2*k)
    have hcomp : ContDiff ℝ n ((fun t : ℝ => t^(2*k)) ∘ L) :=
      hL.comp_continuousLinearMap
    simpa [L, Function.comp_def] using hcomp.contDiffAt
  rw [iteratedFDeriv_smul_const_apply hcont,
    coordinate_monomial_iteratedFDeriv_zero k n hn]
  ext m
  simp

lemma base_drift_contDiff (n : ℕ) : ContDiff ℝ n baseDrift := by
  apply contDiff_pi.2
  intro i
  fin_cases i
  · change ContDiff ℝ n (fun _ : State => (0 : ℝ))
    exact contDiff_const
  · change ContDiff ℝ n (fun p : State => p 2)
    exact coordinate_contDiff 2 n
  · change ContDiff ℝ n (fun _ : State => (0 : ℝ))
    exact contDiff_const
  · change ContDiff ℝ n (fun p : State =>
      (2 * (p 0) * (p 2) + p 1)^2 / 2 +
      (2 * (p 0) * (p 2) + 4 * p 1)^2 / 2 - (p 0)^2 * (p 1)^2)
    have h0 : ContDiff ℝ n (fun p : State => p 0) := coordinate_contDiff 0 n
    have h1 : ContDiff ℝ n (fun p : State => p 1) := coordinate_contDiff 1 n
    have h2 : ContDiff ℝ n (fun p : State => p 2) := coordinate_contDiff 2 n
    fun_prop

lemma vector_monomial_contDiff (k n : ℕ) :
    ContDiff ℝ n (fun p : State => (x p)^(2*k) • ez) := by
  have hx : ContDiff ℝ n x := by
    change ContDiff ℝ n (fun p : State => p 0)
    exact coordinate_contDiff 0 n
  have hm : ContDiff ℝ n (fun p : State => x p ^ (2*k)) := hx.pow _
  have he : ContDiff ℝ n (fun _ : State => ez) := contDiff_const
  exact hm.smul he

lemma perturbation_jet_agreement (k N : ℕ) (hk : 1 ≤ k) (hkn : 2*k > N) :
    iteratedFDeriv ℝ N (pertDrift k) 0 = iteratedFDeriv ℝ N (pertDrift 0) 0 := by
  have hbase := base_drift_contDiff N
  have hmon := vector_monomial_contDiff k N
  have hadd : iteratedFDeriv ℝ N
      (fun p : State => baseDrift p + (x p)^(2*k) • ez) 0 =
      iteratedFDeriv ℝ N baseDrift 0 +
        iteratedFDeriv ℝ N (fun p : State => (x p)^(2*k) • ez) 0 := by
    exact iteratedFDeriv_add_apply hbase.contDiffAt hmon.contDiffAt
  have hk0 : k ≠ 0 := by omega
  rw [show pertDrift k =
        (fun p : State => baseDrift p + (x p)^(2*k) • ez) by
      funext p
      simp [pertDrift, hk0],
    show pertDrift 0 = baseDrift by
      funext p
      simp [pertDrift]]
  rw [hadd, vector_monomial_iteratedFDeriv_zero k N
    (lt_of_le_of_lt (by omega) hkn)]
  simp

lemma field_jet_agreement (k N : ℕ) (hk : 1 ≤ k) (hkn : 2*k > N) :
    jetAgreement k N := by
  intro j n hn
  fin_cases j
  · exact perturbation_jet_agreement k n hk (lt_of_le_of_lt hn hkn)
  · rfl
  · rfl


lemma exists_high_order_jet_agreement (N : ℕ) :
    ∃ k, 1 ≤ k ∧ 2*k > N ∧ jetAgreement k N := by
  refine ⟨N+1, by omega, by omega, ?_⟩
  exact field_jet_agreement (N+1) N (by omega) (by omega)

lemma not_stlc_of_sectionNonnegative (k : ℕ) (hsec : sectionNonnegative k) :
    ¬ Trajectory.stlc k := by
  rcases hsec with ⟨Tk, hTk, hnonneg⟩
  intro hstlc
  have hTpos : 0 < Tk / 2 := by linarith
  have hTin : Tk / 2 ≤ Tk := by linarith
  have hinter : (0 : State) ∈ interior (Trajectory.reachable k (Tk / 2)) :=
    hstlc (Tk / 2) hTpos
  have hnhds : Trajectory.reachable k (Tk / 2) ∈ nhds (0 : State) :=
    mem_interior_iff_mem_nhds.mp hinter
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
  let δ : ℝ := min (ε / 2) 1
  have hδ : 0 < δ := by positivity
  let q : State := ![0, 0, 0, -δ]
  have hqball : q ∈ Metric.ball (0 : State) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖q‖ = δ := by
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg hδ.le]
        intro i
        fin_cases i <;> simp [q, δ, abs_of_pos hδ] <;> positivity
      · simpa [q, abs_of_pos hδ] using (norm_le_pi_norm q 3)
    rw [show q - 0 = q by simp, hnorm]
    dsimp [δ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hqreach : q ∈ Trajectory.reachable k (Tk / 2) := hball hqball
  have hqsec : x q = 0 := by simp [q, x]
  have hqnonneg : 0 ≤ z q := hnonneg (Tk / 2) hTpos hTin q hqreach hqsec
  have hqz : z q = -δ := by simp [q, z]
  linarith

lemma finiteJetCounterexample_of_section
    (hsec : ∀ k : ℕ, 1 ≤ k → sectionNonnegative k) :
    finiteJetCounterexample := by
  intro N
  rcases exists_high_order_jet_agreement N with ⟨k, hk, hkn, hj⟩
  exact ⟨k, hk, hkn, hj, not_stlc_of_sectionNonnegative k (hsec k hk)⟩

end
end FourDimensionalSTLC


namespace FourDimensionalSTLC
open MeasureTheory Set Filter Topology Asymptotics
noncomputable section

lemma section_nonnegative_of_barrier {k : ℕ} (hk : 1 ≤ k) :
    sectionNonnegative k := by
  let Ck : ℝ := (2^(4*k+1) : ℝ) * (Nat.factorial (2*k-1) : ℝ) / 3
  let Tk : ℝ := min (1/8 : ℝ) (1 / (2 * (2*k+1) * Ck))
  have hfac : 0 < (Nat.factorial (2*k-1) : ℝ) := by positivity
  have hCk : 0 < Ck := by
    dsimp [Ck]
    positivity
  have hTk : 0 < Tk := by
    dsimp [Tk]
    positivity
  refine ⟨Tk, hTk, ?_⟩
  intro T hTpos hTTk p hp hx0
  rcases hp with ⟨τ, hτ0, hτT, γ, rfl⟩
  by_cases hτ : τ = 0
  · subst τ
    simp [Trajectory.endpoint, γ.initial, z]
  have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ)
  rcases exists_x_peak γ hτ0 with ⟨s, hs, hpeak⟩
  let a : ℝ := |x (γ.path s)|
  by_cases ha0 : a = 0
  · have hxall : ∀ t ∈ Icc 0 τ, x (γ.path t) = 0 := by
      intro t ht
      have hh := hpeak t ht
      have hpeak0 : |x (γ.path s)| = 0 := by simpa [a] using ha0
      have hlt : |x (γ.path t)| ≤ 0 := by rw [← hpeak0]; exact hh
      have : |x (γ.path t)| = 0 := le_antisymm hlt (abs_nonneg _)
      exact abs_eq_zero.mp this
    have hbase_nonneg : 0 ≤ ∫ t in 0..τ,
        squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2 := by
      have hnon : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
          0 ≤ squareCost (γ.controlU t) (γ.path t) -
            (x (γ.path t))^2 * (y (γ.path t))^2 := by
        filter_upwards [γ.controls.2.2] with t hctl
        intro htI
        have htI' : t ∈ Ioc 0 τ := by simpa [uIoc, hτ0] using htI
        have hx := hxall t ⟨htI'.1.le, htI'.2⟩
        rw [hx]
        simp [squareCost]
        have hu := hctl ⟨htI'.1.le, htI'.2⟩ |>.1
        have h1 : 0 ≤ (1 + γ.controlU t) / 2 := by linarith [abs_le.mp hu]
        have h2 : 0 ≤ (1 - γ.controlU t) / 2 := by linarith [abs_le.mp hu]
        positivity
      have hI : IntervalIntegrable (fun t => squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2) volume 0 τ :=
        trajectory_base_integrable γ hτ0
      exact intervalIntegral.integral_nonneg_of_ae_restrict hτ0 (by
        apply (ae_restrict_iff' (μ := volume) measurableSet_Icc).2
        have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
          rw [ae_iff]
          simp
        filter_upwards [hnon, hne] with t ht htne
        intro htIcc
        apply ht
        have htIoc : t ∈ Ioc 0 τ :=
          ⟨lt_of_le_of_ne htIcc.1 (Ne.symm htne), htIcc.2⟩
        simpa [uIoc, hτ0] using htIoc)
    have hz := trajectory_z_split γ hτ0
    have hk0 : k ≠ 0 := by omega
    simp [hk0] at hz
    have hpert : 0 ≤ ∫ t in 0..τ, (x (γ.path t))^(2*k) := by
      have hnon : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ → 0 ≤ (x (γ.path t))^(2*k) := by
        filter_upwards [] with t ht
        exact Even.pow_nonneg ⟨k, by omega⟩ _
      have hI : IntervalIntegrable (fun t => (x (γ.path t))^(2*k)) volume 0 τ := by
        have hc : ContinuousOn (fun t => (x (γ.path t))^(2*k)) (uIcc 0 τ) := by
          have hcx : ContinuousOn (fun t => x (γ.path t)) (uIcc 0 τ) :=
            (γ.ac 0).continuousOn
          exact hcx.pow _
        exact hc.intervalIntegrable
      exact intervalIntegral.integral_nonneg_of_ae_restrict hτ0 (by
        apply (ae_restrict_iff' (μ := volume) measurableSet_Icc).2
        have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
          rw [ae_iff]
          simp
        filter_upwards [hnon, hne] with t ht htne
        intro htIcc
        apply ht
        have htIoc : t ∈ Ioc 0 τ :=
          ⟨lt_of_le_of_ne htIcc.1 (Ne.symm htne), htIcc.2⟩
        simpa [uIoc, hτ0] using htIoc)
    have hz' : z γ.endpoint =
        (∫ t in 0..τ, squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2) +
        ∫ t in 0..τ, (x (γ.path t))^(2*k) := by
      simpa [z, x, y] using hz
    nlinarith [hz', hbase_nonneg, hpert]
  · have ha : 0 < a := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ha0)
    have haτ : a ≤ τ := by
      have hsbound := trajectory_x_bound_at γ hτ0 hs.1 hs.2
      dsimp [a]
      exact le_trans hsbound hs.2
    have ha8 : a ≤ 1/8 := by
      have hT8 : T ≤ 1/8 := le_trans hTTk (min_le_left _ _)
      have hτle : τ ≤ T := hτT
      exact le_trans haτ (le_trans hτle hT8)
    have hxa : ∀ t ∈ Ioc 0 τ, |x (γ.path t)| ≤ a := by
      intro t ht
      exact hpeak t ⟨ht.1.le, ht.2⟩
    have hbase := trajectory_rough_integral_lower ha ha8 hτ0 γ hxa hx0
    have hpeakint := peak_monomial_integral_lower (k := k) γ hτ0 hs hpeak ha
    have hpeakint' : a^(2*k+1) / (2^(2*k+1) : ℝ) ≤
        ∫ t in 0..τ, |x (γ.path t)|^(2*k) := by
      have hid : (a/2)^(2*k) * (a/2) = a^(2*k+1) / (2^(2*k+1) : ℝ) := by
        rw [show 2*k+1 = 2*k + 1 by rfl, pow_succ]
        rw [show a/2 = a * (1/2) by ring]
        rw [mul_pow]
        have hcancel : (1 / 2 : ℝ)^(2*k) * 2^(2*k) = 1 := by
          rw [← mul_pow]
          norm_num
        field_simp
        ring_nf
        simp [hcancel]
      rw [hid] at hpeakint
      exact hpeakint
    have hz := trajectory_z_split γ hτ0
    have hk0 : k ≠ 0 := by omega
    simp [hk0, abs_pow] at hz
    have hexp := exp_neg_poly_bound hk ha
    have hT8 : T ≤ 1/8 := le_trans hTTk (min_le_left _ _)
    have hτ3 : τ^3 ≤ T^3 := by
      exact pow_le_pow_left₀ (by positivity) hτT 3
    have hCbound : Ck * T^3 ≤ 1 / (2 * (2*k+1) : ℝ) := by
      have hTk2 := le_trans hTTk (min_le_right _ _)
      have hT1 : T ≤ 1 := by linarith
      have hT3 : T^3 ≤ T := by nlinarith [sq_nonneg T, hT1]
      have hden : 0 < 2 * (2 * (k:ℝ) + 1) * Ck := by positivity
      have hmul := (le_div_iff₀ hden).mp hTk2
      have hden2 : 0 < 2 * (2 * (k:ℝ) + 1) := by positivity
      have hlin : Ck * T ≤ 1 / (2 * (2 * (k:ℝ) + 1)) := by
        apply (le_div_iff₀ hden2).2
        nlinarith [hmul]
      have hCT : Ck * T^3 ≤ Ck * T :=
        mul_le_mul_of_nonneg_left hT3 hCk.le
      exact le_trans hCT hlin
    have herror : (2 * (deltaCutoff a)^2 * τ^3 / 3) ≤
        (a^(2*k+1) : ℝ) / (2^(2*k+1) : ℝ) / (2*k+1) := by
      have hδ : (deltaCutoff a)^2 = a^2 * Real.exp (-1/(2*a)) := by
        rw [deltaCutoff, pow_two]
        calc
          a * Real.exp (-1 / (4*a)) * (a * Real.exp (-1 / (4*a))) =
              a^2 * (Real.exp (-1 / (4*a)) * Real.exp (-1 / (4*a))) := by ring
          _ = a^2 * Real.exp (-1/(4*a) + -1/(4*a)) := by rw [Real.exp_add]
          _ = a^2 * Real.exp (-1/(2*a)) := by congr 2 <;> ring
      rw [hδ]
      have hE := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (2 * a^2 * τ^3 / 3))
      have hpow : 0 ≤ a := ha.le
      have hfacpow : 0 ≤ (Nat.factorial (2*k-1) : ℝ) := le_of_lt hfac
      have hEτ :
          2 * a^2 * Real.exp (-1/(2*a)) * τ^3 / 3 ≤
            2 * a^2 * ((Nat.factorial (2*k-1) : ℝ) * (2*a)^(2*k-1)) * τ^3 / 3 := by
        nlinarith [hE]
      have hτstep :
          2 * a^2 * ((Nat.factorial (2*k-1) : ℝ) * (2*a)^(2*k-1)) * τ^3 / 3 ≤
            2 * a^2 * ((Nat.factorial (2*k-1) : ℝ) * (2*a)^(2*k-1)) * T^3 / 3 := by
        have hc : 0 ≤ 2 * a^2 * ((Nat.factorial (2*k-1) : ℝ) * (2*a)^(2*k-1)) / 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hτ3 hc]
      have hscale :
          2 * a^2 * ((Nat.factorial (2*k-1) : ℝ) * (2*a)^(2*k-1)) * T^3 / 3 =
            Ck * T^3 * (a^(2*k+1) / (2^(2*k+1) : ℝ)) := by
        dsimp [Ck]
        field_simp
        ring_nf
        have ha_pow : a ^ 2 * a ^ (k * 2 - 1) = a ^ (k * 2 + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have h2_pow : (2 : ℝ) ^ (k * 2) * 2 ^ (k * 2 - 1) * 4 =
            2 ^ (k * 4) * 2 := by
          rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_add, ← pow_add, ← pow_succ]
          congr 1
          omega
        calc
          a ^ 2 * a ^ (k * 2 - 1) * 2 ^ (k * 2) * 2 ^ (k * 2 - 1) * 4 =
              (a ^ 2 * a ^ (k * 2 - 1)) *
                (2 ^ (k * 2) * 2 ^ (k * 2 - 1) * 4) := by ring
          _ = a ^ (k * 2 + 1) * (2 ^ (k * 4) * 2) := by rw [ha_pow, h2_pow]
          _ = a * a ^ (k * 2) * 2 ^ (k * 4) * 2 := by ring
      have hB : 0 ≤ a^(2*k+1) / (2^(2*k+1) : ℝ) := by positivity
      have hcoef := mul_le_mul_of_nonneg_right hCbound hB
      have htarget :
          (1 / (2 * (2 * (k:ℝ) + 1))) *
              (a^(2*k+1) / (2^(2*k+1) : ℝ)) ≤
            a^(2*k+1) / (2^(2*k+1) : ℝ) / (2*k+1) := by
        have hkpos : 0 < (2 * (k:ℝ) + 1) := by positivity
        have hBdiv : 0 ≤ (a^(2*k+1) / (2^(2*k+1) : ℝ)) / (2*k+1) :=
          div_nonneg hB hkpos.le
        calc
          (1 / (2 * (2 * (k:ℝ) + 1))) *
              (a^(2*k+1) / (2^(2*k+1) : ℝ)) =
              (1/2 : ℝ) * (a^(2*k+1) / (2^(2*k+1) : ℝ) / (2*k+1)) := by
                field_simp
          _ ≤ a^(2*k+1) / (2^(2*k+1) : ℝ) / (2*k+1) := by
            exact mul_le_of_le_one_left hBdiv (by norm_num)
      have hleft : 2 * (a^2 * Real.exp (-1/(2*a))) * τ^3 / 3 ≤
          Ck * T^3 * (a^(2*k+1) / (2^(2*k+1) : ℝ)) := by
        have hchain := le_trans hEτ hτstep
        calc
          2 * (a^2 * Real.exp (-1/(2*a))) * τ^3 / 3 ≤
              2 * a^2 * ((Nat.factorial (2*k-1) : ℝ) * (2*a)^(2*k-1)) * T^3 / 3 := by
                simpa [mul_assoc] using hchain
          _ = Ck * T^3 * (a^(2*k+1) / (2^(2*k+1) : ℝ)) := hscale
      exact le_trans hleft (le_trans hcoef htarget)
    have hz' : z γ.endpoint =
        (∫ t in 0..τ, squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2) +
        ∫ t in 0..τ, (x (γ.path t))^(2*k) := by
      simpa [z, x, y] using hz
    have hpeakint'' : a^(2*k+1) / (2^(2*k+1) : ℝ) ≤
        ∫ t in 0..τ, (x (γ.path t))^(2*k) := by
      have hfun : (fun t => |x (γ.path t)|^(2*k)) =
          (fun t => (x (γ.path t))^(2*k)) := by
        funext t
        simpa using (Even.pow_abs ⟨k, by omega⟩ (x (γ.path t)))
      rw [hfun] at hpeakint'
      exact hpeakint'
    have hpge : 2 * (deltaCutoff a)^2 * τ^3 / 3 ≤
        ∫ t in 0..τ, (x (γ.path t))^(2*k) := by
      have hkpos : 0 < (2 * (k:ℝ) + 1) := by positivity
      have hB : 0 ≤ a^(2*k+1) / (2^(2*k+1) : ℝ) := by positivity
      have hB_le : a^(2*k+1) / (2^(2*k+1) : ℝ) / (2*k+1) ≤
          a^(2*k+1) / (2^(2*k+1) : ℝ) := by
        apply (div_le_iff₀ hkpos).2
        nlinarith
      exact le_trans herror (le_trans hB_le hpeakint'')
    have hsum := add_le_add hbase hpge
    have hsum' : 0 ≤
        (∫ t in 0..τ, squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2) +
        ∫ t in 0..τ, (x (γ.path t))^(2*k) := by
      convert hsum using 1 <;> ring
    rw [hz']
    exact hsum'


end
end FourDimensionalSTLC


namespace FourDimensionalSTLC
noncomputable section

lemma section_nonnegative_all : ∀ k : ℕ, 1 ≤ k → sectionNonnegative k := by
  intro k hk
  exact section_nonnegative_of_barrier hk

lemma finiteJetCounterexample_proved : finiteJetCounterexample := by
  exact finiteJetCounterexample_of_section section_nonnegative_all

lemma theorem1_1_proved_conjuncts :
    (∀ k : ℕ, 1 ≤ k → sectionNonnegative k) ∧ finiteJetCounterexample := by
  exact ⟨section_nonnegative_all, finiteJetCounterexample_proved⟩

end
end FourDimensionalSTLC
