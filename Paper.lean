module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

@[expose] public section

/-!
An independent vector formulation of §1. There are no imports from the
proof library. The fields, controls, trajectories and radii are specified
here in terms of Mathlib alone. The equivalence and the two proof terms
are in Audit.lean.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Paper

abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev Fields := Fin 3 → E → E

def vec (x y h z : ℝ) : E := WithLp.toLp 2 ![x, y, h, z]
def ez := vec 0 0 0 1

def qPlus (p : E) := 2 * p 0 * p 2 + p 1
def qMinus (p : E) := 2 * p 0 * p 2 + 4 * p 1

def X₀ (p : E) : E :=
  vec 0 (p 2) 0 ((qPlus p ^ 2 + qMinus p ^ 2) / 2 - (p 0) ^ 2 * (p 1) ^ 2)
def X₁ (p : E) : E :=
  vec 1 0 0 ((qPlus p ^ 2 - qMinus p ^ 2) / 2)
def X₂ (_ : E) : E := vec 0 0 1 0

def X : Fields := ![X₀, X₁, X₂]
def Y (k : ℕ) : Fields :=
  ![fun p => X₀ p + (p 0) ^ (2 * k) • ez, X₁, X₂]

def analytic (F : Fields) : Prop :=
  F 0 0 = 0 ∧ ∀ j p, AnalyticAt ℝ (F j) p

def coordVec (i : Fin 4) : E := EuclideanSpace.single i 1

/-- Iterate ordinary derivatives along coordinates. The empty list gives the
value of the field. Repeated and mixed indices are both allowed. -/
def mixed (n : ℕ) : (Fin n → Fin 4) → (E → E) → E → E :=
  Nat.rec (motive := fun m => (Fin m → Fin 4) → (E → E) → E → E)
    (fun _ f p => f p)
    (fun _ prev i f p => deriv (fun t : ℝ => prev (Fin.tail i) f (p + t • coordVec (i 0))) 0) n

def jets (N : ℕ) (G F : Fields) : Prop :=
  ∀ j, ∀ n : ℕ, n ≤ N → ∀ i : Fin n → Fin 4, mixed n i (G j) 0 = mixed n i (F j) 0

def endpoints (F : Fields) (T : ℝ) : Set E :=
  {q | ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ T ∧
    ∃ (p : ℝ → E) (w : ℝ → ℝ × ℝ),
      AbsolutelyContinuousOnInterval p 0 τ ∧ p 0 = 0 ∧ p τ = q ∧
      NullMeasurable w (volume.restrict (Icc 0 τ)) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 τ),
        w t ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
        HasDerivAt p (F 0 (p t) + (w t).1 • F 1 (p t) + (w t).2 • F 2 (p t)) t}

def stlc (F : Fields) : Prop :=
  ∀ T : ℝ, 0 < T → (0 : E) ∈ interior (endpoints F T)

def b (T : ℝ) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ Metric.ball (0 : E) r ⊆ endpoints X T}

def d (T : ℝ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧ (-s) • ez ∈ endpoints X T}

def statement11 : Prop :=
  analytic X ∧ stlc X ∧
  (∀ k : ℕ, 1 ≤ k → analytic (Y k) ∧
    ∃ Tₖ : ℝ, 0 < Tₖ ∧ ∀ T : ℝ, 0 < T → T ≤ Tₖ →
      endpoints (Y k) T ∩ {p : E | p 0 = 0} ⊆ {p | 0 ≤ p 3}) ∧
  (∀ N k : ℕ, 2 * k > N → jets N (Y k) X ∧ ¬stlc (Y k)) ∧
  (∀ N : ℕ, ∃ k : ℕ, 1 ≤ k ∧ 2 * k > N ∧ analytic (Y k) ∧
    jets N (Y k) X ∧ ¬stlc (Y k))

def statement12 : Prop :=
  Tendsto (fun T : ℝ => T ^ 2 * Real.log (b T)) (𝓝[>] 0) (𝓝 (-1120 / 9)) ∧
  Tendsto (fun T : ℝ => T ^ 2 * Real.log (d T)) (𝓝[>] 0) (𝓝 (-1120 / 9))

end Paper
