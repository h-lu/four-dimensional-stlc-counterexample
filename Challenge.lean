module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

@[expose] public section

/-!
# Finite jets and reachable balls for a four-dimensional system

Haibo Lu, *A four-dimensional polynomial counterexample to finite-jet
determination of small-time local controllability*, §1, Theorems 1.1 and 1.2.

The state coordinates are x, y, h, z. With two measurable inputs u and v in
the fixed square [-1,1]², the first three velocities are u, h, v. In the last
velocity, u weights the two squares by (1+u)/2 and (1-u)/2. Subtract x²y².
The perturbation adds only x^(2k) to this last velocity.

The same base system X is used at every jet order and in both limits.
Reachability allows any duration from zero to the time budget. The radii
refer to the open Euclidean ball and the negative fourth axis of X.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Paper

/-- Euclidean four-space with coordinates x, y, h, z in that order. -/
abbrev E := EuclideanSpace ℝ (Fin 4)
/-- A drift (index 0) and two controlled vector fields (indices 1 and 2). -/
abbrev Fields := Fin 3 → E → E

/-- Assemble the four coordinates into a Euclidean state. -/
def vec (x y h z : ℝ) : E := WithLp.toLp 2 ![x, y, h, z]
/-- Unit vector in the positive fourth direction. -/
def ez := vec 0 0 0 1

/-- The term 2xh + y whose square is selected at u = 1. -/
def qPlus (p : E) := 2 * p 0 * p 2 + p 1
/-- The term 2xh + 4y whose square is selected at u = -1. -/
def qMinus (p : E) := 2 * p 0 * p 2 + 4 * p 1

/-- The drift advances y at speed h and charges the mean square cost less x²y² in z. -/
def X₀ (p : E) : E :=
  vec 0 (p 2) 0 ((qPlus p ^ 2 + qMinus p ^ 2) / 2 - (p 0) ^ 2 * (p 1) ^ 2)
/-- The field multiplied by u drives x and changes the weights of the two squares. -/
def X₁ (p : E) : E :=
  vec 1 0 0 ((qPlus p ^ 2 - qMinus p ^ 2) / 2)
/-- The field multiplied by v drives only h. -/
def X₂ (_ : E) : E := vec 0 0 1 0

/-- The fixed polynomial system of equation (1.3), independent of N and k. -/
def X : Fields := ![X₀, X₁, X₂]
/-- For k ≥ 1, add x^(2k) in the fourth direction to the drift alone. -/
def Y (k : ℕ) : Fields :=
  ![fun p => X₀ p + (p 0) ^ (2 * k) • ez, X₁, X₂]

/-- Equilibrium at zero for zero controls, with all three fields real analytic everywhere. -/
def analytic (F : Fields) : Prop :=
  F 0 0 = 0 ∧ ∀ j p, AnalyticAt ℝ (F j) p

/-- Coordinate unit vector for the indicated state variable. -/
def coordVec (i : Fin 4) : E := EuclideanSpace.single i 1

/-- Iterate ordinary derivatives along coordinates. The empty list gives the
value of the field. Repeated and mixed indices are both allowed. -/
def mixed (n : ℕ) : (Fin n → Fin 4) → (E → E) → E → E :=
  Nat.rec (motive := fun m => (Fin m → Fin 4) → (E → E) → E → E)
    (fun _ f p => f p)
    (fun _ prev i f p => deriv (fun t : ℝ => prev (Fin.tail i) f (p + t • coordVec (i 0))) 0) n

/-- Equality at zero of every mixed partial of each field through total order N. -/
def jets (N : ℕ) (G F : Fields) : Prop :=
  ∀ j, ∀ n : ℕ, n ≤ N → ∀ i : Fin n → Fin 4, mixed n i (G j) 0 = mixed n i (F j) 0

/-- Endpoints from zero in some duration 0 ≤ τ ≤ T. The path is absolutely
continuous. On [0,τ] the control pair is Lebesgue measurable, belongs to
the fixed square almost everywhere and drives the ODE almost everywhere. -/
def endpoints (F : Fields) (T : ℝ) : Set E :=
  {q | ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ T ∧
    ∃ (p : ℝ → E) (w : ℝ → ℝ × ℝ),
      AbsolutelyContinuousOnInterval p 0 τ ∧ p 0 = 0 ∧ p τ = q ∧
      NullMeasurable w (volume.restrict (Icc 0 τ)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 τ),
        w t ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
        HasDerivAt p (F 0 (p t) + (w t).1 • F 1 (p t) + (w t).2 • F 2 (p t)) t}

/-- Small-time local controllability at zero for every positive time budget. -/
def stlc (F : Fields) : Prop :=
  ∀ T : ℝ, 0 < T → (0 : E) ∈ interior (endpoints F T)

/-- Supremum of positive radii of open balls about zero contained in the reachable set. -/
def b (T : ℝ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ Metric.ball (0 : E) r ⊆ endpoints X T}

/-- Supremum of nonnegative depths reached on the negative fourth axis. -/
def d (T : ℝ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ (-s) • ez ∈ endpoints X T}

/-- Theorem 1.1. The fixed analytic system is small-time locally controllable
at zero. Each k ≥ 1 gives a short-time obstruction on the entire x = 0
section. For every order N, every k with 2k > N preserves all derivatives
through order N and destroys controllability. The last clause also records
existence at every order, including zero. -/
theorem theorem_1_1 :
  analytic X ∧ stlc X ∧
  (∀ k : ℕ, 1 ≤ k → analytic (Y k) ∧
    ∃ Tₖ : ℝ, 0 < Tₖ ∧ ∀ T : ℝ, 0 < T → T ≤ Tₖ →
      endpoints (Y k) T ∩ {p : E | p 0 = 0} ⊆ {p | 0 ≤ p 3}) ∧
  (∀ N k : ℕ, 2 * k > N → jets N (Y k) X ∧ ¬stlc (Y k)) ∧
  (∀ N : ℕ, ∃ k : ℕ, 1 ≤ k ∧ 2 * k > N ∧ analytic (Y k) ∧
    jets N (Y k) X ∧ ¬stlc (Y k)) := by
  sorry

/-- Theorem 1.2. For the base system both the centered inradius and
the depth along the negative fourth axis have the same sharp logarithmic
limit, with T tending to zero through positive values. -/
theorem theorem_1_2 :
  Tendsto (fun T : ℝ => T ^ 2 * Real.log (b T)) (𝓝[>] 0) (𝓝 (-1120 / 9)) ∧
  Tendsto (fun T : ℝ => T ^ 2 * Real.log (d T)) (𝓝[>] 0) (𝓝 (-1120 / 9)) := by
  sorry

end Paper
