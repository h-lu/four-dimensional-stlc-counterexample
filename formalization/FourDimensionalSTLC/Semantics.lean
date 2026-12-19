import FourDimensionalSTLC.Explicit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace FourDimensionalSTLC
open MeasureTheory Set
noncomputable section

/-- The zero control and the stationary trajectory at the origin. -/
def zeroPath (_t : ℝ) : State := 0
def zeroTrajectory (k : ℕ) (T : ℝ) : Trajectory k T where
  path := zeroPath
  initial := by simp [zeroPath]
  ac := by
    intro i
    simpa [zeroPath] using
      (ContDiffOn.absolutelyContinuousOnInterval
        (show ContDiffOn ℝ 1 (fun _ : ℝ => (0 : ℝ)) (uIcc 0 T) by fun_prop))
  controlU := fun _ => 0
  controlV := fun _ => 0
  controls := by
    refine ⟨(measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))).aestronglyMeasurable,
      (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))).aestronglyMeasurable, ?_⟩
    refine ae_of_all volume ?_
    intro t ht
    simp
  equation := by
    refine ae_of_all volume ?_
    intro t ht i
    fin_cases i <;> by_cases hk : k = 0 <;>
      simp [hk, zeroPath, rhs, pertDrift, baseDrift, controlOne, controlTwo, ez,
        qPlus, qMinus, x, y, h] <;>
      exact hasDerivAt_const t (0 : ℝ)

lemma waiting_at_origin (k : ℕ) {T : ℝ} :
    (0 : State) ∈ Trajectory.reachesInExactly k T := by
  exact ⟨zeroTrajectory k T, by simp [Trajectory.endpoint, zeroTrajectory, zeroPath]⟩

lemma reachable_contains_origin (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (0 : State) ∈ Trajectory.reachable k T := by
  refine ⟨T, hT, le_rfl, zeroTrajectory k T, ?_⟩
  simp [Trajectory.endpoint, zeroTrajectory, zeroPath]



def Trajectory.truncate {nk : ℕ} {T s : ℝ} (γ : Trajectory nk T)
    (hT0 : 0 ≤ T) (hs0 : 0 ≤ s) (hsT : s ≤ T) : Trajectory nk s where
  path := γ.path
  initial := γ.initial
  ac := by
    intro i
    apply γ.ac i |>.mono
    simp [uIcc, hT0, hs0]
    intro t ht
    exact ⟨ht.1, le_trans ht.2 hsT⟩
  controlU := γ.controlU
  controlV := γ.controlV
  controls := by
    refine ⟨γ.controls.1, γ.controls.2.1, ?_⟩
    filter_upwards [γ.controls.2.2] with t ht hts
    apply ht
    exact ⟨hts.1, le_trans hts.2 hsT⟩
  equation := by
    filter_upwards [γ.equation] with t ht hts i
    exact ht ⟨hts.1, le_trans hts.2 hsT⟩ i

lemma trajectory_x_bound {k : ℕ} {τ : ℝ} (γ : Trajectory k τ) (hτ : 0 ≤ τ) :
    |x γ.endpoint| ≤ τ := by
  have hderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
      deriv (fun s => γ.path s 0) t = γ.controlU t := by
    filter_upwards [γ.equation] with t ht
    intro htI
    have htI' : t ∈ Ioc 0 τ := by simpa [uIoc, hτ] using htI
    exact (ht htI' 0).deriv.trans (by rw [rhs_x])
  have hnorm : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
      ‖deriv (fun s => γ.path s 0) t‖ ≤ 1 := by
    filter_upwards [hderiv, γ.controls.2.2] with t htder htctl
    intro htI
    rw [htder htI]
    have htI' : t ∈ Ioc 0 τ := by simpa [uIoc, hτ] using htI
    exact htctl ⟨htI'.1.le, htI'.2⟩ |>.1
  have hnormint := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (C := (1 : ℝ)) hnorm
  have hac := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub (γ.ac 0)
  have hinit : γ.path 0 0 = 0 := by simpa [γ.initial]
  have hac' : (∫ (t : ℝ) in 0..τ, deriv (fun s => γ.path s 0) t) =
      x γ.endpoint := by
    calc
      _ = γ.path τ 0 - γ.path 0 0 := hac
      _ = x γ.endpoint := by simp [hinit, Trajectory.endpoint, x]
  rw [hac'] at hnormint
  simpa [Real.norm_eq_abs, abs_of_nonneg hτ] using hnormint

lemma trajectory_h_bound {k : ℕ} {τ : ℝ} (γ : Trajectory k τ) (hτ : 0 ≤ τ) :
    |h γ.endpoint| ≤ τ := by
  have hderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
      deriv (fun s => γ.path s 2) t = γ.controlV t := by
    filter_upwards [γ.equation] with t ht
    intro htI
    have htI' : t ∈ Ioc 0 τ := by simpa [uIoc, hτ] using htI
    exact (ht htI' 2).deriv.trans (by rw [rhs_h])
  have hnorm : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
      ‖deriv (fun s => γ.path s 2) t‖ ≤ 1 := by
    filter_upwards [hderiv, γ.controls.2.2] with t htder htctl
    intro htI
    rw [htder htI]
    have htI' : t ∈ Ioc 0 τ := by simpa [uIoc, hτ] using htI
    exact htctl ⟨htI'.1.le, htI'.2⟩ |>.2
  have hnormint := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (C := (1 : ℝ)) hnorm
  have hac := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub (γ.ac 2)
  have hinit : γ.path 0 2 = 0 := by simpa [γ.initial]
  have hac' : (∫ (t : ℝ) in 0..τ, deriv (fun s => γ.path s 2) t) =
      h γ.endpoint := by
    calc
      _ = γ.path τ 2 - γ.path 0 2 := hac
      _ = h γ.endpoint := by simp [hinit, Trajectory.endpoint, h]
  rw [hac'] at hnormint
  simpa [Real.norm_eq_abs, abs_of_nonneg hτ] using hnormint


lemma trajectory_x_bound_at {k : ℕ} {T s : ℝ} (γ : Trajectory k T)
    (hT0 : 0 ≤ T) (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    |x (γ.path s)| ≤ s := by
  change |γ.path s 0| ≤ s
  simpa only [Trajectory.endpoint, Trajectory.truncate, x] using
    (trajectory_x_bound (Trajectory.truncate γ hT0 hs0 hsT) hs0)

lemma trajectory_h_bound_at {k : ℕ} {T s : ℝ} (γ : Trajectory k T)
    (hT0 : 0 ≤ T) (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    |h (γ.path s)| ≤ s := by
  change |γ.path s 2| ≤ s
  simpa only [Trajectory.endpoint, Trajectory.truncate, h] using
    (trajectory_h_bound (Trajectory.truncate γ hT0 hs0 hsT) hs0)


lemma h_sq_integral_bound {k : ℕ} {T : ℝ} (γ : Trajectory k T) (hT : 0 ≤ T) :
    ∫ t in 0..T, (h (γ.path t))^2 ≤ T^3 / 3 := by
  let f : ℝ → ℝ := fun t => (h (γ.path t))^2
  let g : ℝ → ℝ := fun t => t^2
  have hf : ContinuousOn f (uIcc 0 T) := by
    have hc : ContinuousOn (fun t => h (γ.path t)) (uIcc 0 T) :=
      (γ.ac 2).continuousOn
    exact (hc.pow 2).congr (fun t ht => by rfl)
  have hg : ContinuousOn g (uIcc 0 T) := by fun_prop
  have hmono : ∀ t ∈ Icc 0 T, f t ≤ g t := by
    intro t ht
    have hh := trajectory_h_bound_at γ hT ht.1 ht.2
    have hh' : |γ.path t 2| ≤ t := by simpa [h] using hh
    have hsq : |γ.path t 2|^2 ≤ t^2 :=
      (sq_le_sq₀ (abs_nonneg _) ht.1).2 hh'
    simpa [f, g, h, sq_abs] using hsq
  have hle := intervalIntegral.integral_mono_on (μ := volume) hT hf.intervalIntegrable hg.intervalIntegrable hmono
  have hpow : (∫ t in 0..T, t^2) = T^3 / 3 := by
    have hder : ∀ t ∈ uIcc (0:ℝ) T, HasDerivAt (fun s : ℝ => s^3 / 3) (t^2) t := by
      intro t ht
      convert ((hasDerivAt_pow 3 t).div_const 3) using 1 <;> ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hg.intervalIntegrable
    simpa [hT, pow_succ, div_eq_mul_inv] using hi
  rw [hpow] at hle
  exact hle


lemma trajectory_base_integrable {k : ℕ} {T : ℝ} (γ : Trajectory k T) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => squareCost (γ.controlU t) (γ.path t) -
      (x (γ.path t))^2 * (y (γ.path t))^2) volume 0 T := by
  let f : ℝ → ℝ := fun t => squareCost (γ.controlU t) (γ.path t) -
      (x (γ.path t))^2 * (y (γ.path t))^2
  let g : ℝ → ℝ := fun t => (if k = 0 then 0 else (x (γ.path t))^(2*k))
  let F : ℝ → ℝ := fun t => f t + g t
  have hzderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      deriv (fun s => γ.path s 3) t = F t := by
    filter_upwards [γ.equation] with t ht
    intro htI
    have htI' : t ∈ Ioc 0 T := by simpa [uIoc, hT] using htI
    simpa [F, f, g, rhs_apply] using (ht htI' 3).deriv
  have hderivI : IntervalIntegrable (deriv (fun s => γ.path s 3)) volume 0 T :=
    (γ.ac 3).intervalIntegrable_deriv
  have hF_I : IntervalIntegrable F volume 0 T := by
    apply hderivI.congr_ae
    apply (ae_restrict_iff' (μ := volume) measurableSet_uIoc).2
    filter_upwards [hzderiv] with t ht
    exact ht
  have hg_cont : ContinuousOn g (uIcc 0 T) := by
    by_cases hk : k = 0
    · simpa [g, hk] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (uIcc 0 T))
    · have hc : ContinuousOn (fun t => x (γ.path t)) (uIcc 0 T) := by
        exact (γ.ac 0).continuousOn
      have hgdef : g = (fun t => (x (γ.path t))^(2*k)) := by
        funext t
        simp [g, hk]
      rw [hgdef]
      convert hc.pow (2*k) using 1
  have hg_I : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable
  have hf_I : IntervalIntegrable f volume 0 T := by
    have := hF_I.sub hg_I
    simpa [F] using this
  simpa [f] using hf_I

lemma base_integral_lower_of_ae_barrier {k : ℕ} {T C : ℝ} (γ : Trajectory k T)
    (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hbar : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      -C * (h (γ.path t))^2 ≤
        squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2) :
    -(C * T^3 / 3) ≤
      ∫ t in 0..T, squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2 := by
  let f : ℝ → ℝ := fun t => -C * (h (γ.path t))^2
  let g : ℝ → ℝ := fun t => squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2
  have hf : IntervalIntegrable f volume 0 T := by
    have hc : ContinuousOn (fun t => (h (γ.path t))^2) (uIcc 0 T) :=
      ((γ.ac 2).continuousOn.pow 2)
    simpa [f] using (hc.const_mul (-C)).intervalIntegrable
  have hg : IntervalIntegrable g volume 0 T := by
    simpa [g] using trajectory_base_integrable γ hT
  have hae : f ≤ᵐ[volume.restrict (Icc 0 T)] g := by
    apply (ae_restrict_iff' (μ := volume) measurableSet_Icc).2
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hbar, hne] with t ht hne0
    intro htIcc
    apply ht
    have htIoc : t ∈ Ioc 0 T :=
      ⟨lt_of_le_of_ne htIcc.1 (Ne.symm hne0), htIcc.2⟩
    simpa [uIoc, hT] using htIoc
  have hmono := intervalIntegral.integral_mono_ae_restrict (μ := volume) hT hf hg hae
  have hh := h_sq_integral_bound γ hT
  rw [show (∫ t in 0..T, f t) = -C * (∫ t in 0..T, (h (γ.path t))^2) by
    simp [f, intervalIntegral.integral_const_mul]] at hmono
  have hcalc0 := mul_le_mul_of_nonpos_left hh (by linarith : -C ≤ 0)
  have hcalc : -(C * T^3 / 3) ≤ -C * (∫ t in 0..T, (h (γ.path t))^2) := by
    nlinarith [hcalc0]
  have : -(C * T^3 / 3) ≤ ∫ t in 0..T, g t := le_trans hcalc hmono
  simpa [g] using this


/-- The terminal z-coordinate is the interval integral of the fourth component of
its a.e. ODE.  This keeps the perturbation term explicit for later estimates. -/
lemma trajectory_z_integral_decomposition {k : ℕ} {T : ℝ} (γ : Trajectory k T)
    (hT : 0 ≤ T) :
    z γ.endpoint =
      ∫ t in 0..T,
        (squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2 +
          (if k = 0 then 0 else (x (γ.path t))^(2*k))) := by
  have hzderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      deriv (fun s => γ.path s 3) t =
        (squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2 +
          (if k = 0 then 0 else (x (γ.path t))^(2*k))) := by
    filter_upwards [γ.equation] with t ht
    intro htI
    have htI' : t ∈ Ioc 0 T := by simpa [uIoc, hT] using htI
    simpa [rhs_apply] using (ht htI' 3).deriv
  have hint := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub (γ.ac 3)
  have hinit : γ.path 0 3 = 0 := by simpa [γ.initial]
  calc
    z γ.endpoint = γ.path T 3 - γ.path 0 3 := by simp [Trajectory.endpoint, z, hinit]
    _ = ∫ t in 0..T, deriv (fun s => γ.path s 3) t := hint.symm
    _ = ∫ t in 0..T,
        (squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2 +
          (if k = 0 then 0 else (x (γ.path t))^(2*k))) :=
      intervalIntegral.integral_congr_ae hzderiv

lemma trajectory_z_split {k : ℕ} {T : ℝ} (γ : Trajectory k T) (hT : 0 ≤ T) :
    z γ.endpoint =
      (∫ t in 0..T, squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2) +
      (if k = 0 then 0 else ∫ t in 0..T, (x (γ.path t))^(2*k)) := by
  let f : ℝ → ℝ := fun t => squareCost (γ.controlU t) (γ.path t) -
          (x (γ.path t))^2 * (y (γ.path t))^2
  let g : ℝ → ℝ := fun t => (if k = 0 then 0 else (x (γ.path t))^(2*k))
  let F : ℝ → ℝ := fun t => f t + g t
  have hzderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 T →
      deriv (fun s => γ.path s 3) t = F t := by
    filter_upwards [γ.equation] with t ht
    intro htI
    have htI' : t ∈ Ioc 0 T := by simpa [uIoc, hT] using htI
    simpa [F, f, g, rhs_apply] using (ht htI' 3).deriv
  have hderivI : IntervalIntegrable (deriv (fun s => γ.path s 3)) volume 0 T :=
    (γ.ac 3).intervalIntegrable_deriv
  have hF_I : IntervalIntegrable F volume 0 T := by
    apply hderivI.congr_ae
    apply (ae_restrict_iff' (μ := volume) measurableSet_uIoc).2
    filter_upwards [hzderiv] with t ht
    exact ht
  have hg_cont : ContinuousOn g (uIcc 0 T) := by
    by_cases hk : k = 0
    · simpa [g, hk] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (uIcc 0 T))
    · have hc : ContinuousOn (fun t => x (γ.path t)) (uIcc 0 T) := by
        exact (γ.ac 0).continuousOn
      have hgdef : g = (fun t => (x (γ.path t))^(2*k)) := by
        funext t
        simp [g, hk]
      rw [hgdef]
      convert hc.pow (2*k) using 1
  have hg_I : IntervalIntegrable g volume 0 T := hg_cont.intervalIntegrable
  have hf_I : IntervalIntegrable f volume 0 T := by
    have := hF_I.sub hg_I
    simpa [F] using this
  have hsplit := intervalIntegral.integral_add hf_I hg_I
  have hz := trajectory_z_integral_decomposition γ hT
  rw [hz]
  by_cases hk : k = 0
  · simpa [F, f, g, hk] using hsplit
  · simpa [F, f, g, hk] using hsplit


lemma endpoint_nonnegative_of_integral_bounds {k : ℕ} {T L : ℝ}
    (γ : Trajectory k T) (hT : 0 ≤ T)
    (hbase : -L ≤ ∫ t in 0..T, squareCost (γ.controlU t) (γ.path t) -
      (x (γ.path t))^2 * (y (γ.path t))^2)
    (hgain : L ≤ if k = 0 then 0 else ∫ t in 0..T, (x (γ.path t))^(2*k)) :
    0 ≤ z γ.endpoint := by
  rw [trajectory_z_split γ hT]
  linarith


lemma degenerate_section_nonnegative {k : ℕ} {τ : ℝ} (γ : Trajectory k τ)
    (hτ : 0 ≤ τ)
    (hx : ∀ t ∈ Icc 0 τ, x (γ.path t) = 0) :
    0 ≤ z γ.endpoint := by
  have hzderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
      deriv (fun s => γ.path s 3) t = squareCost (γ.controlU t) (γ.path t) := by
    filter_upwards [γ.equation] with t ht
    intro htI
    have htI' : t ∈ Ioc 0 τ := by simpa [uIoc, hτ] using htI
    have htC : t ∈ Icc 0 τ := ⟨htI'.1.le, htI'.2⟩
    have hxt := hx t htC
    change γ.path t 0 = 0 at hxt
    have he := (ht htI' 3).deriv
    rw [rhs_apply] at he
    by_cases hk : k = 0 <;> simpa [x, y, hxt, hk] using he
  have hnonneg : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
      0 ≤ deriv (fun s => γ.path s 3) t := by
    filter_upwards [hzderiv, γ.controls.2.2] with t hder hctl
    intro htI
    rw [hder htI]
    have hu := hctl (by
      have htI' : t ∈ Ioc 0 τ := by simpa [uIoc, hτ] using htI
      exact ⟨htI'.1.le, htI'.2⟩)
    have hu₁ : 0 ≤ (1 + γ.controlU t) / 2 := by linarith [abs_le.mp hu.1]
    have hu₂ : 0 ≤ (1 - γ.controlU t) / 2 := by linarith [abs_le.mp hu.1]
    rw [squareCost]
    positivity
  have hnonnegint : 0 ≤ ∫ (t : ℝ) in 0..τ, deriv (fun s => γ.path s 3) t := by
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      rw [ae_iff]
      simp
    have hnonneg' : 0 ≤ᵐ[volume.restrict (Icc 0 τ)]
        deriv (fun s => γ.path s 3) := by
      apply (ae_restrict_iff' (μ := volume) measurableSet_Icc).2
      filter_upwards [hnonneg, hne] with t ht hne0
      intro htIcc
      apply ht
      have htIoc : t ∈ Ioc 0 τ :=
        ⟨lt_of_le_of_ne htIcc.1 (Ne.symm hne0), htIcc.2⟩
      simpa [uIoc, hτ] using htIoc
    exact intervalIntegral.integral_nonneg_of_ae_restrict hτ hnonneg'
  have hac := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub (γ.ac 3)
  have hinit : γ.path 0 3 = 0 := by simpa [γ.initial]
  have hac' : (∫ (t : ℝ) in 0..τ, deriv (fun s => γ.path s 3) t) = z γ.endpoint := by
    calc
      _ = γ.path τ 3 - γ.path 0 3 := hac
      _ = z γ.endpoint := by simp [hinit, Trajectory.endpoint, z]
  rw [hac'] at hnonnegint
  exact hnonnegint

lemma traj_y_bound_crude {k : ℕ} {τ : ℝ} (γ : Trajectory k τ) (hτ : 0 ≤ τ) :
    |y γ.endpoint| ≤ τ^2 := by
  have hderiv : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
      deriv (fun s => γ.path s 1) t = γ.path t 2 := by
    filter_upwards [γ.equation] with t ht
    intro htI
    have htI' : t ∈ Ioc 0 τ := by simpa [uIoc, hτ] using htI
    exact (ht htI' 1).deriv.trans (by simp [rhs_y, h])
  have hnorm : ∀ᵐ t ∂volume, t ∈ uIoc 0 τ →
      ‖deriv (fun s => γ.path s 1) t‖ ≤ τ := by
    filter_upwards [hderiv] with t htder
    intro htI
    rw [htder htI]
    have htI' : t ∈ Ioc 0 τ := by simpa [uIoc, hτ] using htI
    have hht := trajectory_h_bound_at γ hτ htI'.1.le htI'.2
    simpa [Real.norm_eq_abs, h] using hht.trans (le_trans htI'.2 le_rfl)
  have hnormint := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (C := τ) hnorm
  have hac := AbsolutelyContinuousOnInterval.integral_deriv_eq_sub (γ.ac 1)
  have hinit : γ.path 0 1 = 0 := by simpa [γ.initial]
  have hac' : (∫ (t : ℝ) in 0..τ, deriv (fun s => γ.path s 1) t) =
      y γ.endpoint := by
    calc
      _ = γ.path τ 1 - γ.path 0 1 := hac
      _ = y γ.endpoint := by simp [hinit, Trajectory.endpoint, y]
  rw [hac'] at hnormint
  simpa [Real.norm_eq_abs, abs_of_nonneg hτ, abs_mul, pow_two] using hnormint
lemma traj_x_increment_bound {k : ℕ} {T s t : ℝ} (γ : Trajectory k T)
    (hT : 0 ≤ T) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |x (γ.path t) - x (γ.path s)| ≤ t - s := by
  have hac : AbsolutelyContinuousOnInterval (fun r => γ.path r 0) s t := by
    apply γ.ac 0 |>.mono
    simp [uIcc, hT, hs, hst, ht]
    intro r hr
    exact ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have hderiv : ∀ᵐ r ∂volume, r ∈ uIoc s t →
      deriv (fun q => γ.path q 0) r = γ.controlU r := by
    filter_upwards [γ.equation] with r hr
    intro hrI
    have hrI'' : r ∈ Ioc s t := by simpa [uIoc, hst] using hrI
    have hrI' : r ∈ Ioc 0 T := ⟨lt_of_le_of_lt hs hrI''.1, le_trans hrI''.2 ht⟩
    exact (hr hrI' 0).deriv.trans (by rw [rhs_x])
  have hnorm : ∀ᵐ r ∂volume, r ∈ uIoc s t →
      ‖deriv (fun q => γ.path q 0) r‖ ≤ 1 := by
    filter_upwards [hderiv, γ.controls.2.2] with r hder hctl
    intro hrI
    rw [hder hrI]
    have hrI' : r ∈ Icc 0 T := by
      have hri : r ∈ Ioc s t := by simpa [uIoc, hst] using hrI
      exact ⟨le_trans hs hri.1.le, le_trans hri.2 ht⟩
    exact hctl hrI' |>.1
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := (1 : ℝ)) hnorm
  have hac' := hac.integral_deriv_eq_sub
  have h_eq : (∫ r in s..t, deriv (fun q => γ.path q 0) r) =
      x (γ.path t) - x (γ.path s) := by
    calc
      _ = γ.path t 0 - γ.path s 0 := hac'
      _ = _ := by rfl
  rw [h_eq] at hint
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using hint
lemma exists_x_peak {k : ℕ} {τ : ℝ} (γ : Trajectory k τ) (hτ : 0 ≤ τ) :
    ∃ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, |x (γ.path t)| ≤ |x (γ.path s)| := by
  have hcomp : ContinuousOn (fun t => |x (γ.path t)|) (Icc 0 τ) := by
    have hc : ContinuousOn (fun t => γ.path t 0) (Icc 0 τ) :=
      (γ.ac 0).continuousOn.mono (by simp [uIcc, hτ])
    exact continuous_abs.continuousOn.comp hc (by intro t ht; exact mem_univ _)
  rcases (isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hτ⟩⟩ hcomp) with ⟨s, hs, hmax⟩
  exact ⟨s, hs, hmax⟩

/-- A continuous lower bound can be integrated on an oriented interval. -/
lemma intervalIntegral_lower_of_continuous {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (uIcc a b))
    (hbound : ∀ t ∈ Icc a b, c ≤ f t) :
    c * (b-a) ≤ ∫ t in a..b, f t := by
  have hm := intervalIntegral.integral_mono_on hab
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (c : ℝ)) volume a b)
    hf.intervalIntegrable hbound
  rw [intervalIntegral.integral_const] at hm
  simpa [smul_eq_mul, mul_comm] using hm

/-- On the half-window preceding a positive x-peak, the even x-monomial has a
uniform lower bound.  This is the local quantitative ingredient used by the
peak-excursion barrier estimate. -/
lemma peak_window_monomial_lower {m k : ℕ} {T : ℝ} (γ : Trajectory m T)
    (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc 0 T)
    (_hpeak : ∀ t ∈ Icc 0 T, |x (γ.path t)| ≤ |x (γ.path s)|)
    (hpos : 0 < |x (γ.path s)|) :
    ((|x (γ.path s)| / 2)^(2*k)) * (|x (γ.path s)| / 2) ≤
      ∫ t in (s - |x (γ.path s)| / 2)..s, |x (γ.path t)|^(2*k) := by
  let a : ℝ := |x (γ.path s)|
  have ha : 0 < a := hpos
  have hsa : a ≤ s := by
    have hinc := traj_x_increment_bound (s := 0) (t := s) γ hT
      (by norm_num) hs.1 hs.2
    have hzero : γ.path 0 0 = 0 := congrFun γ.initial 0
    simpa [x, hzero, sub_zero, a] using hinc
  have hab : s - a/2 ≤ s := by linarith
  have hleft : 0 ≤ s - a/2 := by linarith
  have hright : s ≤ T := hs.2
  have hcont : ContinuousOn (fun t => |x (γ.path t)|^(2*k)) (uIcc (s-a/2) s) := by
    have hc : ContinuousOn (fun t => |x (γ.path t)|) (uIcc (s-a/2) s) := by
      have hcx : ContinuousOn (fun t => γ.path t 0) (uIcc (s-a/2) s) :=
        (γ.ac 0).continuousOn.mono (by
          intro t ht
          have ht' : t ∈ Icc (s-a/2) s := by simpa [uIcc, hab] using ht
          have ht'' : t ∈ Icc 0 T := ⟨le_trans hleft ht'.1, le_trans ht'.2 hs.2⟩
          simpa [uIcc, hT] using ht'')
      exact continuous_abs.continuousOn.comp hcx (by intro t ht; exact mem_univ _)
    exact hc.pow _
  have hbound : ∀ t ∈ Icc (s-a/2) s,
      (a/2)^(2*k) ≤ |x (γ.path t)|^(2*k) := by
    intro t ht
    have hinc := traj_x_increment_bound (s := t) (t := s) γ hT
      (by linarith [ht.1, hleft]) (by linarith [ht.2]) (by linarith [hs.2])
    have htri : |x (γ.path s)| ≤ |x (γ.path t)| + |x (γ.path s) - x (γ.path t)| := by
      calc
        |x (γ.path s)| = |x (γ.path t) + (x (γ.path s) - x (γ.path t))| := by
          congr 1 <;> ring
        _ ≤ |x (γ.path t)| + |x (γ.path s) - x (γ.path t)| :=
          abs_add_le _ _
    have hlow : a/2 ≤ |x (γ.path t)| := by
      have hdist : |x (γ.path s) - x (γ.path t)| ≤ s - t := by
        exact hinc
      have htri' : a ≤ |x (γ.path t)| + |x (γ.path s) - x (γ.path t)| := by
        simpa [a] using htri
      have hsum : |x (γ.path t)| + |x (γ.path s) - x (γ.path t)| ≤
          |x (γ.path t)| + (s - t) := by
        simpa [add_comm, add_left_comm, add_assoc] using
          (add_le_add_left hdist |x (γ.path t)|)
      have hle := le_trans htri' hsum
      linarith [ht.1, hle]
    have hbase : 0 ≤ a/2 := by linarith
    exact pow_le_pow_left₀ hbase hlow (2*k)
  have hmain := intervalIntegral_lower_of_continuous hab hcont hbound
  convert hmain using 1 <;>
    simp [a, sub_eq_add_neg, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

lemma peak_monomial_integral_lower {m k : ℕ} {T : ℝ} (γ : Trajectory m T)
    (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc 0 T)
    (hpeak : ∀ t ∈ Icc 0 T, |x (γ.path t)| ≤ |x (γ.path s)|)
    (hpos : 0 < |x (γ.path s)|) :
    ((|x (γ.path s)| / 2)^(2*k)) * (|x (γ.path s)| / 2) ≤
      ∫ t in 0..T, |x (γ.path t)|^(2*k) := by
  let a : ℝ := |x (γ.path s)|
  have ha : 0 < a := hpos
  have hsa : a ≤ s := by
    have hinc := traj_x_increment_bound (s := 0) (t := s) γ hT
      (by norm_num) hs.1 hs.2
    have hzero : γ.path 0 0 = 0 := congrFun γ.initial 0
    simpa [x, hzero, sub_zero, a] using hinc
  have hab : s - a/2 ≤ s := by linarith
  have hleft : 0 ≤ s - a/2 := by linarith
  have hfull : ContinuousOn (fun t => |x (γ.path t)|^(2*k)) (uIcc 0 T) := by
    have hc : ContinuousOn (fun t => |x (γ.path t)|) (uIcc 0 T) := by
      have hcx : ContinuousOn (fun t => γ.path t 0) (uIcc 0 T) :=
        (γ.ac 0).continuousOn
      exact continuous_abs.continuousOn.comp hcx (by intro t ht; exact mem_univ _)
    exact hc.pow _
  have hwin := peak_window_monomial_lower (k := k) γ hT hs hpeak hpos
  let f : ℝ → ℝ := fun t => |x (γ.path t)|^(2*k)
  have hI0 : IntervalIntegrable f volume 0 (s-a/2) :=
    hfull.intervalIntegrable.mono_set (by
      intro t ht
      have ht' : t ∈ Icc 0 (s-a/2) := by simpa [uIcc, hleft] using ht
      have hupper : s-a/2 ≤ T := le_trans (by linarith [hleft]) hs.2
      have ht'' : t ∈ Icc 0 T := ⟨ht'.1, le_trans ht'.2 hupper⟩
      simpa [uIcc, hT] using ht'')
  have hIw : IntervalIntegrable f volume (s-a/2) s :=
    hfull.intervalIntegrable.mono_set (by
      intro t ht
      have ht' : t ∈ Icc (s-a/2) s := by simpa [uIcc, hab] using ht
      have ht'' : t ∈ Icc 0 T := ⟨le_trans hleft ht'.1, le_trans ht'.2 hs.2⟩
      simpa [uIcc, hT] using ht'')
  have hI0s : IntervalIntegrable f volume 0 s :=
    hfull.intervalIntegrable.mono_set (by
      intro t ht
      have ht' : t ∈ Icc 0 s := by simpa [uIcc, hs.1, hs.2] using ht
      have ht'' : t ∈ Icc 0 T := ⟨ht'.1, le_trans ht'.2 hs.2⟩
      simpa [uIcc, hT] using ht'')
  have hIsT : IntervalIntegrable f volume s T :=
    hfull.intervalIntegrable.mono_set (by
      intro t ht
      have ht' : t ∈ Icc s T := by simpa [uIcc, hs.2] using ht
      have ht'' : t ∈ Icc 0 T := ⟨le_trans hs.1 ht'.1, ht'.2⟩
      simpa [uIcc, hT] using ht'')
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hI0 hIw
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hI0s hIsT
  have hnon0 : 0 ≤ ∫ t in 0..(s-a/2), f t :=
    intervalIntegral.integral_nonneg_of_ae (by linarith) (Filter.Eventually.of_forall (fun t => by
      dsimp [f]; positivity))
  have hnonT : 0 ≤ ∫ t in s..T, f t :=
    intervalIntegral.integral_nonneg_of_ae hs.2 (Filter.Eventually.of_forall (fun t => by
      dsimp [f]; positivity))
  have hmain : (a/2)^(2*k) * (a/2) ≤ ∫ t in (s-a/2)..s, f t := by
    simpa [f, a, mul_comm, mul_left_comm, mul_assoc] using hwin
  have htotal : (a/2)^(2*k) * (a/2) ≤ ∫ t in 0..T, f t := by
    calc
      _ ≤ (∫ t in 0..(s-a/2), f t) + (∫ t in (s-a/2)..s, f t) := by
        linarith [hmain, hnon0]
      _ = ∫ t in 0..s, f t := by simpa only using hsplit1
      _ ≤ (∫ t in 0..s, f t) + (∫ t in s..T, f t) := by
        linarith [hnonT]
      _ = ∫ t in 0..T, f t := by simpa only using hsplit2
  simpa [f, a] using htotal


lemma exists_peak_monomial_gain_lower {m k : ℕ} {T : ℝ} (γ : Trajectory m T)
    (hT : 0 ≤ T) :
    ∃ s ∈ Icc 0 T,
      ((|x (γ.path s)| / 2)^(2*k)) * (|x (γ.path s)| / 2) ≤
        ∫ t in 0..T, |x (γ.path t)|^(2*k) := by
  obtain ⟨s, hs, hpeak⟩ := exists_x_peak γ hT
  by_cases hpos : 0 < |x (γ.path s)|
  · exact ⟨s, hs, peak_monomial_integral_lower (k := k) γ hT hs hpeak hpos⟩
  · have hz : |x (γ.path s)| = 0 := le_antisymm (le_of_not_gt hpos) (abs_nonneg _)
    have hnon : 0 ≤ ∫ t in 0..T, |x (γ.path t)|^(2*k) :=
      intervalIntegral.integral_nonneg_of_ae hT (Filter.Eventually.of_forall (fun t => by positivity))
    refine ⟨s, hs, ?_⟩
    have hz0 : γ.path s 0 = 0 := by simpa [x] using hz
    simpa [x, hz0] using hnon


/-- The vector ODE implies the three linear coordinate equations a.e.  This is the
semantic reduction used in every subsequent integral estimate. -/
lemma trajectory_coordinate_equations {k : ℕ} {T : ℝ} (γ : Trajectory k T) :
    ∀ᵐ t ∂volume, t ∈ Ioc 0 T →
      (HasDerivAt (fun s : ℝ => γ.path s 0) (γ.controlU t) t ∧
       HasDerivAt (fun s : ℝ => γ.path s 1) (γ.path t 2) t ∧
       HasDerivAt (fun s : ℝ => γ.path s 2) (γ.controlV t) t ∧
       HasDerivAt (fun s : ℝ => γ.path s 3)
         (squareCost (γ.controlU t) (γ.path t) -
            (x (γ.path t))^2 * (y (γ.path t))^2 +
            (if k = 0 then 0 else (x (γ.path t))^(2*k))) t) := by
  filter_upwards [γ.equation] with t hderiv ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [rhs_x] using hderiv ht 0
  · simpa [rhs_y] using hderiv ht 1
  · simpa [rhs_h] using hderiv ht 2
  · simpa [rhs_apply] using hderiv ht 3

end
end FourDimensionalSTLC
