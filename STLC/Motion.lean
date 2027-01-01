module

public import STLC.Model

@[expose] public section

/-! Coordinate calculus for the triangular systems. The pointwise witnesses
in a step can be recovered measurably as derivatives of two coordinates. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace STLC

def Step (R : ℝ → ℝ) (x y h z : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ HasDerivAt x u t ∧ HasDerivAt y (h t) t ∧
    HasDerivAt h v t ∧ HasDerivAt z (cost u (x t) (y t) (h t) + R (x t)) t

structure Motion (R : ℝ → ℝ) (τ : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  h : ℝ → ℝ
  z : ℝ → ℝ
  x0 : x 0 = 0
  y0 : y 0 = 0
  h0 : h 0 = 0
  z0 : z 0 = 0
  ax : AbsolutelyContinuousOnInterval x 0 τ
  ay : AbsolutelyContinuousOnInterval y 0 τ
  ah : AbsolutelyContinuousOnInterval h 0 τ
  az : AbsolutelyContinuousOnInterval z 0 τ
  step : ∀ᵐ t, t ∈ Icc 0 τ → Step R x y h z t

variable {R : ℝ → ℝ} {τ T : ℝ}

private lemma ode (p : ℝ → State) (t u v : ℝ) :
    (∀ i, HasDerivAt (fun s => p s i)
      (fields R 0 i (p t) + u * fields R 1 i (p t) + v * fields R 2 i (p t)) t) ↔
    HasDerivAt (fun s => p s 0) u t ∧ HasDerivAt (fun s => p s 1) (p t 2) t ∧
    HasDerivAt (fun s => p s 2) v t ∧
    HasDerivAt (fun s => p s 3) (cost u (p t 0) (p t 1) (p t 2) + R (p t 0)) t := by
  have eq : fields R 0 3 (p t) + u * fields R 1 3 (p t) + v * fields R 2 3 (p t) =
      cost u (p t 0) (p t 1) (p t 2) + R (p t 0) := by
    simp [fields, cost, Q]
    ring
  constructor
  · intro h
    exact ⟨by simpa [fields] using h 0, by simpa [fields] using h 1,
      by simpa [fields] using h 2, eq ▸ h 3⟩
  · rintro ⟨hx, hy, hh, hz⟩ i
    fin_cases i
    · simpa [fields] using hx
    · simpa [fields] using hy
    · simpa [fields] using hh
    · exact eq.symm ▸ hz

def Motion.pos (m : Motion R τ) (t : ℝ) := point (m.x t) (m.y t) (m.h t) (m.z t)

theorem Motion.solves (m : Motion R τ) :
    solution (fields R) τ m.pos (deriv m.x) (deriv m.h) := by
  refine ⟨by simp [pos, m.x0, m.y0, m.h0, m.z0], ?_, aemeasurable_deriv _ _,
    aemeasurable_deriv _ _, ?_⟩
  · intro i
    fin_cases i
    · exact m.ax
    · exact m.ay
    · exact m.ah
    · exact m.az
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [m.step] with t ht hmem
    obtain ⟨u, v, hu, hv, hx, hy, hh, hz⟩ := ht hmem
    rw [hx.deriv, hh.deriv]
    exact ⟨hu, hv, (ode m.pos t u v).2 ⟨hx, hy, hh, hz⟩⟩

theorem reachable_iff {q : State} :
    q ∈ reachable (fields R) T ↔ ∃ τ ∈ Icc (0 : ℝ) T, ∃ m : Motion R τ, m.pos τ = q := by
  constructor
  · rintro ⟨τ, ht, p, u, v, ⟨hp, ha, _, _, hl⟩, rfl⟩
    refine ⟨τ, ht, ⟨fun s => p s 0, fun s => p s 1, fun s => p s 2, fun s => p s 3,
      by simp [hp], by simp [hp], by simp [hp], by simp [hp],
      ha 0, ha 1, ha 2, ha 3, ?_⟩, pack _⟩
    rw [ae_restrict_iff' measurableSet_Icc] at hl
    filter_upwards [hl] with t htm hmem
    obtain ⟨hu, hv, heq⟩ := htm hmem
    exact ⟨u t, v t, hu, hv, (ode p t (u t) (v t)).1 heq⟩
  · rintro ⟨τ, ht, m, hq⟩
    exact ⟨τ, ht, _, _, _, m.solves, hq⟩

lemma Q_lower {u x y h r : ℝ} (hu : |u| ≤ 1) (hp : r ≤ qp x y h ^ 2)
    (hm : r ≤ qm x y h ^ 2) : r ≤ Q u x y h := by
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  unfold Q
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (1 + u) / 2 by linarith),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ (1 - u) / 2 by linarith)]

lemma Q_nonneg {u : ℝ} (hu : |u| ≤ 1) (x y h : ℝ) : 0 ≤ Q u x y h :=
  Q_lower hu (sq_nonneg _) (sq_nonneg _)

end STLC
