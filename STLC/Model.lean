module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SimpRw

@[expose] public section

/-! The definitions in §1. Fields and the ODE are written coordinatewise.
The state space, including the metric used in both conclusions, is Euclidean. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace STLC

abbrev State := EuclideanSpace ℝ (Fin 4)
abbrev System := Fin 3 → Fin 4 → State → ℝ

def point (x y h z : ℝ) : State := WithLp.toLp 2 ![x, y, h, z]

@[simp] theorem point0 (x y h z : ℝ) : point x y h z 0 = x := rfl
@[simp] theorem point1 (x y h z : ℝ) : point x y h z 1 = y := rfl
@[simp] theorem point2 (x y h z : ℝ) : point x y h z 2 = h := rfl
@[simp] theorem point3 (x y h z : ℝ) : point x y h z 3 = z := rfl

@[simp] theorem pack (p : State) : point (p 0) (p 1) (p 2) (p 3) = p := by
  ext i
  fin_cases i <;> rfl

@[simp] theorem point_zero : point 0 0 0 0 = 0 := pack 0

def qp (x y h : ℝ) := 2 * x * h + y
def qm (x y h : ℝ) := 2 * x * h + 4 * y
def Q (u x y h : ℝ) := (1 + u) / 2 * qp x y h ^ 2 + (1 - u) / 2 * qm x y h ^ 2
def cost (u x y h : ℝ) := Q u x y h - x ^ 2 * y ^ 2

/-- The optional additive drift is a function of the first coordinate only. -/
def fields (R : ℝ → ℝ) : System :=
  ![![fun _ => 0, fun p => p 2, fun _ => 0,
       fun p => (1 / 2) * (qp (p 0) (p 1) (p 2) ^ 2 + qm (p 0) (p 1) (p 2) ^ 2)
         - (p 0) ^ 2 * (p 1) ^ 2 + R (p 0)],
    ![fun _ => 1, fun _ => 0, fun _ => 0,
       fun p => (1 / 2) * (qp (p 0) (p 1) (p 2) ^ 2 - qm (p 0) (p 1) (p 2) ^ 2)],
    ![fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0]]

def X : System := fields 0
def Y (k : ℕ) : System := fields (fun x => x ^ (2 * k))

def analyticSystem (F : System) : Prop :=
  (∀ i, F 0 i 0 = 0) ∧ ∀ j i p, AnalyticAt ℝ (F j i) p

/-- Equality of all state derivatives (as multilinear maps), including order zero. -/
def sameJet (N : ℕ) (G F : System) : Prop :=
  ∀ j i, ∀ n : ℕ, n ≤ N → iteratedFDeriv ℝ n (G j i) 0 = iteratedFDeriv ℝ n (F j i) 0

/-- Lebesgue measurable on the duration interval, with fixed a.e. cube constraints. -/
def solution (F : System) (τ : ℝ) (p : ℝ → State) (u v : ℝ → ℝ) : Prop :=
  p 0 = 0 ∧
  (∀ i, AbsolutelyContinuousOnInterval (fun t => p t i) 0 τ) ∧
  AEMeasurable u (volume.restrict (Icc 0 τ)) ∧
  AEMeasurable v (volume.restrict (Icc 0 τ)) ∧
  ∀ᵐ t ∂volume.restrict (Icc 0 τ), |u t| ≤ 1 ∧ |v t| ≤ 1 ∧
    ∀ i, HasDerivAt (fun s => p s i)
      (F 0 i (p t) + u t * F 1 i (p t) + v t * F 2 i (p t)) t

def reachable (F : System) (T : ℝ) : Set State :=
  {q | ∃ τ ∈ Icc (0 : ℝ) T, ∃ p u v, solution F τ p u v ∧ p τ = q}

def controllable (F : System) : Prop :=
  ∀ T : ℝ, 0 < T → (0 : State) ∈ interior (reachable F T)

def ez : State := EuclideanSpace.single 3 1

def b (T : ℝ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ Metric.ball (0 : State) r ⊆ reachable X T}

def d (T : ℝ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ (-s) • ez ∈ reachable X T}

theorem axis_eq (s : ℝ) : (-s) • ez = point 0 0 0 (-s) := by
  ext i
  fin_cases i <;> simp [ez]

theorem axis_norm (s : ℝ) : ‖(-s) • ez‖ = |s| := by
  simp [norm_smul, ez]

theorem coord_bound (p : State) (i : Fin 4) : |p i| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p i

theorem reach_mono (F : System) {S T : ℝ} (hst : S ≤ T) :
    reachable F S ⊆ reachable F T := by
  rintro q ⟨τ, hτ, rest⟩
  exact ⟨τ, ⟨hτ.1, hτ.2.trans hst⟩, rest⟩

end STLC
